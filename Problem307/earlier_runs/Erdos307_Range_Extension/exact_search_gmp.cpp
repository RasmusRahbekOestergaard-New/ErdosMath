// Bounded exact Erdos-307 support search. Build with:
// g++ -O3 -std=c++17 exact_search_gmp.cpp -lgmpxx -lgmp -o exact_search_gmp
// All mathematical comparisons use arbitrary-precision integers.
#include <gmpxx.h>
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

using Clock = std::chrono::steady_clock;
using U64 = std::uint64_t;
constexpr unsigned long MOD = 64UL * 63 * 65 * 11;

struct Block { mpz_class m = 1, n = 0; };
struct Timeout {};

struct Search {
    int k, ceiling;
    double seconds;
    std::vector<unsigned long> primes, chosen;
    std::vector<unsigned long> fixed_largest;
    size_t available_primes = 0;
    std::vector<std::vector<Block>> blocks;
    std::vector<unsigned char> residues;
    std::vector<mpz_class> products, numerators;
    Clock::time_point started;
    U64 nodes = 0, pruned = 0, qualifying = 0, modular_rejects = 0;
    U64 square_rejects = 0, square_hits = 0, identity_rejects = 0;
    unsigned long largest = 0;
    bool complete = true;
    std::vector<std::string> solutions;
    double elapsed = 0;

    Search(int size, int maxp, double duration,
           const std::vector<unsigned long> &fixed = {})
        : k(size), ceiling(maxp), seconds(duration), residues(MOD, 0),
          products(size + 1), numerators(size + 1) {
        std::vector<unsigned char> sieve(ceiling + 1, 1);
        sieve[0] = sieve[1] = 0;
        for (long long p = 2; p * p <= ceiling; ++p)
            if (sieve[p])
                for (long long q = p * p; q <= ceiling; q += p) sieve[q] = 0;
        for (int p = 2; p <= ceiling; ++p) if (sieve[p]) primes.push_back(p);
        available_primes = primes.size();
        fixed_largest = fixed;
        if (fixed_largest.size() > static_cast<size_t>(k))
            throw std::runtime_error("More fixed primes than support size");
        for (size_t j = 0; j < fixed_largest.size(); ++j) {
            auto p = fixed_largest[j];
            if (!std::binary_search(primes.begin(), primes.end(), p))
                throw std::runtime_error("Every fixed value must be prime and <= max-prime");
            if (j == 0 && p != static_cast<unsigned long>(ceiling))
                throw std::runtime_error("First fixed prime must equal max-prime");
            if (j && fixed_largest[j - 1] <= p)
                throw std::runtime_error("Fixed largest primes must be strictly descending");
        }
        if (!fixed_largest.empty()) {
            auto cut = std::lower_bound(primes.begin(), primes.end(), fixed_largest.back());
            primes.erase(cut, primes.end());
        }
        for (U64 x = 0; x < MOD; ++x) residues[x * x % MOD] = 1;
        blocks.resize(primes.size() + 1);
        for (size_t i = 0; i <= primes.size(); ++i) {
            blocks[i].push_back(Block{});
            for (size_t j = i; j < primes.size() && j < i + k; ++j) {
                Block b;
                const Block &prev = blocks[i].back();
                b.m = prev.m * primes[j];
                b.n = prev.n * primes[j] + prev.m;
                blocks[i].push_back(std::move(b));
            }
        }
        products[0] = 1;
        numerators[0] = 0;
        for (auto p : fixed_largest) {
            numerators[0] = numerators[0] * p + products[0];
            products[0] *= p;
            chosen.push_back(p);
        }
    }

    // Both roots determine the only possible products A,B, up to exchange.
    void verify(const mpz_class &r,
                const mpz_class &plus, const mpz_class &minus) {
        mpz_class s, d;
        mpz_sqrt(s.get_mpz_t(), plus.get_mpz_t());
        mpz_sqrt(d.get_mpz_t(), minus.get_mpz_t());
        mpz_class sum = s + d;
        if (mpz_odd_p(sum.get_mpz_t())) { ++identity_rejects; return; }
        mpz_class a = sum / 2, b = (s - d) / 2;
        if (a <= 1 || b <= 1 || a * b != r) { ++identity_rejects; return; }
        mpz_class pa = 1, pb = 1, na = 0, nb = 0;
        std::vector<unsigned long> P, Q;
        for (auto p : chosen) {
            bool inP = mpz_divisible_ui_p(a.get_mpz_t(), p);
            bool inQ = mpz_divisible_ui_p(b.get_mpz_t(), p);
            if (inP == inQ) { ++identity_rejects; return; }
            if (inP) { P.push_back(p); pa *= p; na += a / p; }
            else { Q.push_back(p); pb *= p; nb += b / p; }
        }
        if (pa != a || pb != b || na * nb != r) { ++identity_rejects; return; }
        std::ostringstream out;
        out << "{\"P\":[";
        for (size_t j = 0; j < P.size(); ++j) out << (j ? "," : "") << P[j];
        out << "],\"Q\":[";
        for (size_t j = 0; j < Q.size(); ++j) out << (j ? "," : "") << Q[j];
        out << "],\"product_P\":\"" << a << "\",\"product_Q\":\"" << b
            << "\",\"numerator_P\":\"" << na << "\",\"numerator_Q\":\"" << nb << "\"}";
        solutions.push_back(out.str());
    }

    void visit(const mpz_class &m, const mpz_class &n, U64 mr, U64 nr) {
        if (n <= 2 * m) return;
        ++qualifying;
        largest = std::max(largest, fixed_largest.empty() ? chosen.back() : fixed_largest.front());
        U64 plusmod = (nr + 2 * mr) % MOD;
        U64 minusmod = (nr + 2 * MOD - 2 * mr) % MOD;
        if (!residues[plusmod] || !residues[minusmod]) { ++modular_rejects; return; }
        mpz_class plus = n + 2 * m, minus = n - 2 * m;
        // GMP's square predicate uses exact arithmetic, including internal sieves.
        if (!mpz_perfect_square_p(plus.get_mpz_t()) ||
            !mpz_perfect_square_p(minus.get_mpz_t())) { ++square_rejects; return; }
        ++square_hits;
        verify(m, plus, minus);
    }

    // Once the prefix mass exceeds 2, every continuation also qualifies.
    // Descend using residues only; rebuild full integers at the rare leaves
    // which survive the modular filter. This preserves the same support set.
    void dfs_mass_satisfied(size_t i, int need, U64 mr, U64 nr) {
        ++nodes;
        if (seconds > 0 && (nodes & 65535) == 1) {
            if (std::chrono::duration<double>(Clock::now() - started).count() >= seconds)
                throw Timeout{};
        }
        if (need == 0) {
            U64 plusmod = (nr + 2 * mr) % MOD;
            U64 minusmod = (nr + 2 * MOD - 2 * mr) % MOD;
            if (!residues[plusmod] || !residues[minusmod]) {
                ++qualifying;
                largest = std::max(largest, fixed_largest.empty() ? chosen.back() : fixed_largest.front());
                ++modular_rejects;
                return;
            }
            mpz_class m = 1, n = 0;
            for (auto p : chosen) { n = n * p + m; m *= p; }
            if (n <= 2 * m) throw std::runtime_error("Internal mass invariant failed");
            visit(m, n, mr, nr);
            return;
        }
        if (primes.size() < static_cast<size_t>(need)) return;
        const size_t last = primes.size() - need;
        while (i <= last) {
            auto p = primes[i];
            chosen.push_back(p);
            dfs_mass_satisfied(i + 1, need - 1, mr * p % MOD, (nr * p + mr) % MOD);
            chosen.pop_back();
            ++i;
        }
    }

    void dfs(size_t i, int need, int depth, U64 mr, U64 nr) {
        const mpz_class &m = products[depth], &n = numerators[depth];
        if (n > 2 * m) {
            dfs_mass_satisfied(i, need, mr, nr);
            return;
        }
        ++nodes;
        if (seconds > 0 && (nodes & 65535) == 1) {
            if (std::chrono::duration<double>(Clock::now() - started).count() >= seconds)
                throw Timeout{};
        }
        if (need == 0) { visit(m, n, mr, nr); return; }
        if (primes.size() < static_cast<size_t>(need)) return;
        const size_t last = primes.size() - need;
        while (i <= last) {
            const Block &best = blocks[i][need];
            if (n * best.m + best.n * m <= 2 * m * best.m) { ++pruned; return; }
            auto p = primes[i];
            mpz_mul_ui(products[depth + 1].get_mpz_t(), m.get_mpz_t(), p);
            mpz_mul_ui(numerators[depth + 1].get_mpz_t(), n.get_mpz_t(), p);
            numerators[depth + 1] += m;
            chosen.push_back(p);
            dfs(i + 1, need - 1, depth + 1, mr * p % MOD, (nr * p + mr) % MOD);
            chosen.pop_back();
            ++i;
        }
    }

    void run() {
        started = Clock::now();
        try {
            dfs(0, k - static_cast<int>(fixed_largest.size()), 0,
                mpz_fdiv_ui(products[0].get_mpz_t(), MOD),
                mpz_fdiv_ui(numerators[0].get_mpz_t(), MOD));
        }
        catch (const Timeout &) { complete = false; }
        elapsed = std::chrono::duration<double>(Clock::now() - started).count();
    }

    std::string json() const {
        mpz_class combinations;
        size_t remaining = k - fixed_largest.size();
        if (remaining <= primes.size())
            mpz_bin_uiui(combinations.get_mpz_t(), primes.size(), remaining);
        std::ostringstream out;
        out.precision(9);
        out << "{\n"
            << "  \"engine\": \"C++17 with GMP exact integers\",\n"
            << "  \"support_size\": " << k << ",\n"
            << "  \"max_prime\": " << ceiling << ",\n"
            << "  \"available_primes\": " << available_primes << ",\n"
            << "  \"eligible_unfixed_primes\": " << primes.size() << ",\n"
            << "  \"fixed_largest_primes\": [";
        for (size_t j = 0; j < fixed_largest.size(); ++j)
            out << (j ? "," : "") << fixed_largest[j];
        out << "],\n"
            << "  \"possible_supports_before_pruning\": " << combinations << ",\n"
            << "  \"supports_with_reciprocal_sum_gt_2\": " << qualifying << ",\n"
            << "  \"rejected_by_modular_square_test\": " << modular_rejects << ",\n"
            << "  \"rejected_by_integer_square_test\": " << square_rejects << ",\n"
            << "  \"passed_both_square_tests\": " << square_hits << ",\n"
            << "  \"rejected_by_original_identity\": " << identity_rejects << ",\n"
            << "  \"largest_prime_in_visited_qualifying_support\": " << largest << ",\n"
            << "  \"nodes\": " << nodes << ",\n"
            << "  \"pruned_prefixes\": " << pruned << ",\n"
            << "  \"complete_for_stated_size_and_prime_ceiling\": " << (complete ? "true" : "false") << ",\n"
            << "  \"elapsed_seconds\": " << elapsed << ",\n"
            << "  \"scope_note\": \"Exact bounded computation, not a Lean proof. Any fixed_largest_primes restrict the scope to precisely those largest primes, in descending order. Partial runs do not exclude their full scope.\",\n"
            << "  \"solutions\": [";
        for (size_t i = 0; i < solutions.size(); ++i) out << (i ? "," : "") << solutions[i];
        out << "]\n}\n";
        return out.str();
    }
};

int main(int argc, char **argv) {
    try {
        int size = 59, ceiling = 793;
        double seconds = 30;
        std::string output;
        std::vector<unsigned long> fixed;
        for (int i = 1; i < argc; ++i) {
            std::string arg = argv[i];
            if (i + 1 >= argc) throw std::runtime_error("Missing argument value");
            std::string value = argv[++i];
            if (arg == "--size") size = std::stoi(value);
            else if (arg == "--max-prime") ceiling = std::stoi(value);
            else if (arg == "--seconds") seconds = std::stod(value);
            else if (arg == "--output") output = value;
            else if (arg == "--fixed-largest") {
                std::stringstream csv(value);
                std::string token;
                while (std::getline(csv, token, ',')) fixed.push_back(std::stoul(token));
                if (fixed.empty()) throw std::runtime_error("Empty fixed-largest list");
            }
            else throw std::runtime_error("Unknown argument: " + arg);
        }
        if (size < 1 || ceiling < 2 || ceiling > 10000000 || seconds < 0)
            throw std::runtime_error("Require size>=1, 2<=max-prime<=10000000, seconds>=0");
        Search search(size, ceiling, seconds, fixed);
        search.run();
        std::string report = search.json();
        if (!output.empty()) {
            std::ofstream file(output);
            if (!file) throw std::runtime_error("Cannot create output file");
            file << report;
            if (!file) throw std::runtime_error("Cannot write output file");
        }
        std::cout << report << std::flush;
        return 0;
    } catch (const std::exception &e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
