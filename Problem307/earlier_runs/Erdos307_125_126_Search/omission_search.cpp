// Exact bounded Erdos-307 search by enumerating the omitted primes.
// Build: g++ -O3 -std=c++17 omission_search.cpp -lgmpxx -lgmp -o omission_search
#include <gmpxx.h>
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <limits>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>
#include <iostream>

using U64 = std::uint64_t;
using Clock = std::chrono::steady_clock;
constexpr U64 MOD = 64ULL * 63 * 65 * 11;
constexpr U64 MOD_B = 17ULL * 19 * 23 * 31 * 37 * 41;
struct Timeout {};

static void increment(U64 &x) {
    if (x == std::numeric_limits<U64>::max()) throw std::runtime_error("Counter overflow");
    ++x;
}
static mpz_class choose(size_t n, size_t k) {
    mpz_class x;
    if (k <= n) mpz_bin_uiui(x.get_mpz_t(), n, k);
    return x;
}

struct Search {
    int left, right, ceiling, size, omissions;
    double seconds;
    bool require_max, complete = true;
    std::vector<unsigned long> primes, prefix;
    std::vector<size_t> eligible;
    std::vector<bool> omitted;
    std::vector<unsigned char> residues;
    std::vector<std::vector<unsigned char>> residues_b;
    std::vector<unsigned long> small_b = {17, 19, 23, 31, 37, 41};
    std::vector<mpz_class> weight, thresholds, remaining, removed_product;
    std::vector<std::vector<mpz_class>> all_mass_threshold;
    std::vector<U64> weight_mod;
    std::vector<U64> weight_mod_b;
    std::vector<size_t> omitted_indices;
    mpz_class K = 1, H = 0, possible, mass_pruned = 0;
    U64 kmod = 1, nodes = 0, qualifying = 0, pruned_prefixes = 0;
    U64 kmod_b = 1, hmod_b = 0;
    U64 modular_rejects = 0, square_rejects = 0, square_hits = 0, identity_rejects = 0;
    U64 reconstructed_wrong_sizes = 0;
    size_t start_index = 0;
    int need_at_start = 0;
    Clock::time_point started, heartbeat;
    double elapsed = 0;
    std::vector<std::string> solutions, other_solutions;

    Search(int nl, int nr, int cap, double duration, bool fixed_max,
           const std::vector<unsigned long> &fixed_prefix)
        : left(nl), right(nr), ceiling(cap), size(nl + nr), seconds(duration),
          require_max(fixed_max), prefix(fixed_prefix), residues(MOD, 0) {
        std::vector<unsigned char> sieve(ceiling + 1, 1);
        sieve[0] = sieve[1] = 0;
        for (long long p = 2; p * p <= ceiling; ++p)
            if (sieve[p]) for (long long q = p * p; q <= ceiling; q += p) sieve[q] = 0;
        for (int p = 2; p <= ceiling; ++p) if (sieve[p]) primes.push_back(p);
        if (primes.size() < static_cast<size_t>(size))
            throw std::runtime_error("Prime pool smaller than the requested combined size");
        if (require_max && primes.back() != static_cast<unsigned long>(ceiling))
            throw std::runtime_error("require-largest needs a prime max-prime");
        omissions = static_cast<int>(primes.size()) - size;
        if (omissions > 12) throw std::runtime_error("This engine supports at most 12 omissions");
        if (prefix.size() > static_cast<size_t>(omissions))
            throw std::runtime_error("Omission prefix longer than total omissions");
        omitted.assign(primes.size(), false);
        omitted_indices.reserve(omissions);
        for (size_t j = 0; j < primes.size(); ++j) {
            auto p = primes[j];
            H = H * p + K;
            K *= p;
            if (!require_max || j + 1 < primes.size()) eligible.push_back(j);
        }
        kmod = mpz_fdiv_ui(K.get_mpz_t(), MOD);
        kmod_b = mpz_fdiv_ui(K.get_mpz_t(), MOD_B);
        hmod_b = mpz_fdiv_ui(H.get_mpz_t(), MOD_B);
        for (auto p : primes) {
            weight.push_back(K / p);
            weight_mod.push_back(mpz_fdiv_ui(weight.back().get_mpz_t(), MOD));
            weight_mod_b.push_back(mpz_fdiv_ui(weight.back().get_mpz_t(), MOD_B));
        }
        for (U64 x = 0; x < MOD; ++x) residues[x * x % MOD] = 1;
        for (auto m : small_b) {
            residues_b.emplace_back(m, 0);
            for (U64 x = 0; x < m; ++x) residues_b.back()[x * x % m] = 1;
        }
        remaining.resize(omissions + 1);
        removed_product.resize(omissions + 1);
        remaining[0] = H;
        removed_product[0] = 1;
        for (size_t j = 0; j < prefix.size(); ++j) {
            auto p = prefix[j];
            if (j && prefix[j - 1] >= p)
                throw std::runtime_error("Omission prefix must be strictly increasing");
            auto it = std::lower_bound(primes.begin(), primes.end(), p);
            if (it == primes.end() || *it != p)
                throw std::runtime_error("Every omission prefix value must be prime in the pool");
            size_t index = it - primes.begin();
            auto e = std::lower_bound(eligible.begin(), eligible.end(), index);
            if (e == eligible.end() || *e != index)
                throw std::runtime_error("Cannot omit the required largest prime");
            start_index = e - eligible.begin() + 1;
            omitted[index] = true;
            omitted_indices.push_back(index);
            remaining[0] -= weight[index];
            removed_product[0] *= p;
        }
        need_at_start = omissions - static_cast<int>(prefix.size());
        possible = choose(eligible.size() - start_index, need_at_start);
        // Removing the largest available primes loses the least mass.
        // These are a valid best-case bound for every suffix with enough choices.
        thresholds.push_back(2 * K);
        for (int need = 1; need <= omissions; ++need)
            thresholds.push_back(thresholds.back() + weight[eligible[eligible.size() - need]]);
        // Removing the smallest available primes loses the MOST mass.
        // Above this threshold all continuations necessarily remain >2.
        all_mass_threshold.resize(eligible.size() + 1);
        for (size_t i = 0; i <= eligible.size(); ++i) {
            all_mass_threshold[i].push_back(2 * K);
            for (int need = 1; need <= omissions && i + need <= eligible.size(); ++need)
                all_mass_threshold[i].push_back(
                    all_mass_threshold[i].back() + weight[eligible[i + need - 1]]);
        }
    }

    std::string answer_json(std::vector<unsigned long> P, std::vector<unsigned long> Q,
                            mpz_class a, mpz_class b, mpz_class u, mpz_class v,
                            bool target) {
        if (target && static_cast<int>(P.size()) != left) {
            std::swap(P, Q); std::swap(a, b); std::swap(u, v);
        }
        std::ostringstream s;
        s << "{\"P\":[";
        for (size_t j = 0; j < P.size(); ++j) s << (j ? "," : "") << P[j];
        s << "],\"Q\":[";
        for (size_t j = 0; j < Q.size(); ++j) s << (j ? "," : "") << Q[j];
        s << "],\"product_P\":\"" << a << "\",\"product_Q\":\"" << b
          << "\",\"numerator_P\":\"" << u << "\",\"numerator_Q\":\"" << v << "\"}";
        return s.str();
    }

    void verify(const mpz_class &mass_numerator, const mpz_class &d) {
        if (!mpz_divisible_p(K.get_mpz_t(), d.get_mpz_t()) ||
            !mpz_divisible_p(mass_numerator.get_mpz_t(), d.get_mpz_t()))
            throw std::runtime_error("Exact-division invariant failed");
        mpz_class R = K / d, N = mass_numerator / d;
        mpz_class plus = N + 2 * R, minus = N - 2 * R, s, t;
        if (!mpz_perfect_square_p(plus.get_mpz_t()) ||
            !mpz_perfect_square_p(minus.get_mpz_t()))
            throw std::runtime_error("Scaled-square equivalence failed");
        mpz_sqrt(s.get_mpz_t(), plus.get_mpz_t());
        mpz_sqrt(t.get_mpz_t(), minus.get_mpz_t());
        mpz_class sum = s + t;
        if (mpz_odd_p(sum.get_mpz_t())) { increment(identity_rejects); return; }
        mpz_class a = sum / 2, b = (s - t) / 2;
        if (a <= 1 || b <= 1 || a * b != R) { increment(identity_rejects); return; }
        std::vector<unsigned long> P, Q;
        mpz_class pa = 1, pb = 1, u = 0, v = 0;
        for (size_t j = 0; j < primes.size(); ++j) if (!omitted[j]) {
            auto p = primes[j];
            bool inP = mpz_divisible_ui_p(a.get_mpz_t(), p);
            bool inQ = mpz_divisible_ui_p(b.get_mpz_t(), p);
            if (inP == inQ) { increment(identity_rejects); return; }
            if (inP) { P.push_back(p); pa *= p; u += a / p; }
            else { Q.push_back(p); pb *= p; v += b / p; }
        }
        if (pa != a || pb != b || u * v != R) { increment(identity_rejects); return; }
        bool target = (static_cast<int>(P.size()) == left && static_cast<int>(Q.size()) == right)
                   || (static_cast<int>(P.size()) == right && static_cast<int>(Q.size()) == left);
        if (target) solutions.push_back(answer_json(P, Q, a, b, u, v, true));
        else {
            increment(reconstructed_wrong_sizes);
            other_solutions.push_back(answer_json(P, Q, a, b, u, v, false));
        }
    }

    bool passes_modular(U64 nm, U64 dm) const {
        U64 plusmod = dm * ((nm + 2 * kmod) % MOD) % MOD;
        U64 minusmod = dm * ((nm + 2 * MOD - 2 * kmod) % MOD) % MOD;
        if (!residues[plusmod] || !residues[minusmod]) return false;
        // A second independent residue screen uses only the few omissions.
        U64 nb = hmod_b, db = 1;
        for (auto j : omitted_indices) {
            nb = (nb + MOD_B - weight_mod_b[j]) % MOD_B;
            db = db * primes[j] % MOD_B;
        }
        U64 plusb = db * ((nb + 2 * kmod_b) % MOD_B) % MOD_B;
        U64 minusb = db * ((nb + 2 * MOD_B - 2 * kmod_b) % MOD_B) % MOD_B;
        for (size_t j = 0; j < small_b.size(); ++j) {
            auto m = small_b[j];
            if (!residues_b[j][plusb % m] || !residues_b[j][minusb % m]) return false;
        }
        return true;
    }

    void exact_tests(const mpz_class &mass_numerator, const mpz_class &d) {
        // Actual square tests are on (mass_numerator +/- 2K)/d.
        // Multiplication by d^2 preserves whether a nonnegative integer is a square.
        mpz_class plus = d * (mass_numerator + 2 * K);
        mpz_class minus = d * (mass_numerator - 2 * K);
        if (!mpz_perfect_square_p(plus.get_mpz_t()) ||
            !mpz_perfect_square_p(minus.get_mpz_t())) { increment(square_rejects); return; }
        increment(square_hits);
        verify(mass_numerator, d);
    }

    void visit(const mpz_class &mass_numerator, const mpz_class &d, U64 nm, U64 dm) {
        increment(qualifying);
        if (!passes_modular(nm, dm)) { increment(modular_rejects); return; }
        exact_tests(mass_numerator, d);
    }

    void visit_mass_satisfied(U64 nm, U64 dm) {
        increment(qualifying);
        if (!passes_modular(nm, dm)) { increment(modular_rejects); return; }
        mpz_class mass_numerator = H, d = 1;
        for (auto j : omitted_indices) { mass_numerator -= weight[j]; d *= primes[j]; }
        if (mass_numerator <= 2 * K) throw std::runtime_error("Guaranteed-mass invariant failed");
        exact_tests(mass_numerator, d);
    }

    void enter_node() {
        increment(nodes);
        if ((nodes & 16383) == 1) {
            auto now = Clock::now();
            double elapsed_now = std::chrono::duration<double>(now - started).count();
            if (seconds > 0 && elapsed_now >= seconds) throw Timeout{};
            if (std::chrono::duration<double>(now - heartbeat).count() >= 10) {
                std::cerr << "progress nodes=" << nodes << " qualifying=" << qualifying
                          << " seconds=" << elapsed_now << '\n' << std::flush;
                heartbeat = now;
            }
        }
    }

    void dfs_mass_satisfied(size_t i, int need, U64 nm, U64 dm) {
        enter_node();
        if (eligible.size() - i < static_cast<size_t>(need)) return;
        if (need == 0) { visit_mass_satisfied(nm, dm); return; }
        size_t last = eligible.size() - need;
        while (i <= last) {
            size_t j = eligible[i];
            auto p = primes[j];
            omitted[j] = true;
            omitted_indices.push_back(j);
            dfs_mass_satisfied(i + 1, need - 1,
                (nm + MOD - weight_mod[j]) % MOD, dm * p % MOD);
            omitted_indices.pop_back();
            omitted[j] = false;
            ++i;
        }
    }

    void dfs(size_t i, int need, int depth, U64 nm, U64 dm) {
        enter_node();
        if (eligible.size() - i < static_cast<size_t>(need)) return;
        if (remaining[depth] <= thresholds[need]) {
            increment(pruned_prefixes);
            mass_pruned += choose(eligible.size() - i, need);
            return;
        }
        if (need == 0) {
            visit(remaining[depth], removed_product[depth], nm, dm);
            return;
        }
        size_t last = eligible.size() - need;
        if (remaining[depth] > all_mass_threshold[i][need]) {
            while (i <= last) {
                size_t j = eligible[i];
                auto p = primes[j];
                omitted[j] = true;
                omitted_indices.push_back(j);
                dfs_mass_satisfied(i + 1, need - 1,
                    (nm + MOD - weight_mod[j]) % MOD, dm * p % MOD);
                omitted_indices.pop_back();
                omitted[j] = false;
                ++i;
            }
            return;
        }
        while (i <= last) {
            size_t j = eligible[i];
            auto p = primes[j];
            remaining[depth + 1] = remaining[depth] - weight[j];
            removed_product[depth + 1] = removed_product[depth] * p;
            omitted[j] = true;
            omitted_indices.push_back(j);
            dfs(i + 1, need - 1, depth + 1,
                (nm + MOD - weight_mod[j]) % MOD, dm * p % MOD);
            omitted_indices.pop_back();
            omitted[j] = false;
            ++i;
        }
    }

    void run() {
        started = heartbeat = Clock::now();
        try {
            dfs(start_index, need_at_start, 0,
                mpz_fdiv_ui(remaining[0].get_mpz_t(), MOD),
                mpz_fdiv_ui(removed_product[0].get_mpz_t(), MOD));
        } catch (const Timeout &) { complete = false; }
        elapsed = std::chrono::duration<double>(Clock::now() - started).count();
        mpz_class accounted = mass_pruned + mpz_class(std::to_string(qualifying));
        if (complete && accounted != possible)
            throw std::runtime_error("Completed coverage counter invariant failed");
    }

    std::string json() const {
        std::ostringstream s;
        s.precision(9);
        s << "{\n  \"engine\": \"Exact C++/GMP omission enumeration\",\n"
          << "  \"left_size\": " << left << ",\n  \"right_size\": " << right << ",\n"
          << "  \"support_size\": " << size << ",\n  \"max_prime\": " << ceiling << ",\n"
          << "  \"available_primes\": " << primes.size() << ",\n"
          << "  \"omissions\": " << omissions << ",\n"
          << "  \"require_largest_prime\": " << (require_max ? "true" : "false") << ",\n"
          << "  \"omission_prefix\": [";
        for (size_t j = 0; j < prefix.size(); ++j) s << (j ? "," : "") << prefix[j];
        s << "],\n  \"possible_supports_before_pruning\": " << possible << ",\n"
          << "  \"supports_rejected_by_exact_mass_bound\": " << mass_pruned << ",\n"
          << "  \"supports_with_reciprocal_sum_gt_2\": " << qualifying << ",\n"
          << "  \"rejected_by_modular_square_test\": " << modular_rejects << ",\n"
          << "  \"rejected_by_integer_square_test\": " << square_rejects << ",\n"
          << "  \"passed_both_square_tests\": " << square_hits << ",\n"
          << "  \"rejected_by_original_identity\": " << identity_rejects << ",\n"
          << "  \"valid_solutions_with_other_cardinalities\": " << reconstructed_wrong_sizes << ",\n"
          << "  \"nodes\": " << nodes << ",\n  \"pruned_prefixes\": " << pruned_prefixes << ",\n"
          << "  \"complete_for_stated_scope\": " << (complete ? "true" : "false") << ",\n"
          << "  \"elapsed_seconds\": " << elapsed << ",\n"
          << "  \"scope_note\": \"Exact bounded computation, not a Lean proof. Required largest prime or omission prefix restricts the scope. Partial runs do not exclude their full scope.\",\n"
          << "  \"solutions\": [";
        for (size_t j = 0; j < solutions.size(); ++j) s << (j ? "," : "") << solutions[j];
        s << "],\n  \"other_cardinality_solutions\": [";
        for (size_t j = 0; j < other_solutions.size(); ++j) s << (j ? "," : "") << other_solutions[j];
        s << "]\n}\n";
        return s.str();
    }
};

int main(int argc, char **argv) {
    try {
        int left = 125, right = 126, cap = 1607;
        double seconds = 30;
        bool require_max = false;
        std::string output;
        std::vector<unsigned long> prefix;
        for (int j = 1; j < argc; ++j) {
            std::string key = argv[j];
            if (j + 1 >= argc) throw std::runtime_error("Missing argument value");
            std::string value = argv[++j];
            if (key == "--left-size") left = std::stoi(value);
            else if (key == "--right-size") right = std::stoi(value);
            else if (key == "--max-prime") cap = std::stoi(value);
            else if (key == "--seconds") seconds = std::stod(value);
            else if (key == "--require-largest") require_max = std::stoi(value) != 0;
            else if (key == "--output") output = value;
            else if (key == "--omit-prefix") {
                std::stringstream csv(value); std::string token;
                while (std::getline(csv, token, ',')) prefix.push_back(std::stoul(token));
                if (prefix.empty()) throw std::runtime_error("Empty omission prefix");
            } else throw std::runtime_error("Unknown argument: " + key);
        }
        if (left < 1 || right < 1 || left > 10000 || right > 10000 ||
            cap < 2 || cap > 100000 || seconds < 0)
            throw std::runtime_error("Invalid size, ceiling, or duration");
        Search search(left, right, cap, seconds, require_max, prefix);
        search.run();
        std::string report = search.json();
        if (!output.empty()) {
            std::ofstream file(output);
            if (!file) throw std::runtime_error("Cannot create output file");
            file << report;
            if (!file) throw std::runtime_error("Cannot write output file");
        }
        std::cout << report << std::flush;
    } catch (const std::exception &e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
