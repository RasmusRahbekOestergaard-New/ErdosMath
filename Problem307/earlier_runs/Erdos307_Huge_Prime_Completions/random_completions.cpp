// g++ -O3 -std=c++17 random_completions.cpp -lgmpxx -lgmp -o random_completions
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <random>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

using Mask = std::array<std::uint64_t, 4>;
using Clock = std::chrono::steady_clock;
struct Counts {
    std::uint64_t proposals=0, duplicates=0, checked=0, no_positive=0, equal_one=0;
    std::uint64_t below_two=0, noninteger=0, integers=0, reused=0, composite=0, probable=0;
};
struct Best { mpz_class floor=0; std::string json="null"; };

static std::string array_json(const std::vector<unsigned long> &v) {
    std::ostringstream s; s << '[';
    for (size_t j=0;j<v.size();++j) s << (j?",":"") << v[j];
    s << ']'; return s.str();
}
static bool selected(const Mask &m, int j) { return (m[j/64] >> (j%64)) & 1; }
static void flip(Mask &m, int j) { m[j/64] ^= std::uint64_t(1) << (j%64); }
static std::string counts_json(const Counts &c) {
    std::ostringstream s;
    s << "{\"proposals\":"<<c.proposals<<",\"duplicate_core_pairs\":"<<c.duplicates
      <<",\"distinct_core_pairs_checked\":"<<c.checked<<",\"no_positive_completion\":"<<c.no_positive
      <<",\"core_product_equal_one\":"<<c.equal_one<<",\"required_r_below_two\":"<<c.below_two
      <<",\"noninteger_required_r_ge_two\":"<<c.noninteger<<",\"integer_required_r_ge_two\":"<<c.integers
      <<",\"integer_already_in_cores\":"<<c.reused<<",\"fresh_composite_integer\":"<<c.composite
      <<",\"fresh_probable_prime_candidate\":"<<c.probable<<'}';
    return s.str();
}

int main(int argc,char **argv) {
    try {
        std::string input="random_unions.txt", output="random_results.json";
        unsigned long seed=307125126, steps=2500;
        double budget=120;
        for(int i=1;i<argc;++i) {
            std::string key=argv[i];
            if(i+1>=argc) throw std::runtime_error("Missing argument value");
            std::string value=argv[++i];
            if(key=="--input")input=value; else if(key=="--output")output=value;
            else if(key=="--seed")seed=std::stoul(value); else if(key=="--steps")steps=std::stoul(value);
            else if(key=="--seconds")budget=std::stod(value); else throw std::runtime_error("Unknown option");
        }
        if(steps<1 || budget<=0) throw std::runtime_error("Positive steps and duration required");
        std::ifstream in(input);
        if(!in) throw std::runtime_error("Cannot open input");
        std::vector<bool> prime(60001,true);prime[0]=prime[1]=false;
        for(int p=2;p*p<=60000;++p)if(prime[p])for(int q=p*p;q<=60000;q+=p)prime[q]=false;
        auto start=Clock::now(), heartbeat=start;
        Counts total; std::array<Counts,8> by_config;
        std::array<Best,8> best;
        std::vector<std::string> candidates;
        std::set<std::vector<unsigned long>> input_seen;
        std::uint64_t unions_started=0,unions_finished=0;
        bool plan_complete=true, stop=false;
        std::string line;
        while(std::getline(in,line)) {
            if(line.empty())continue;
            std::istringstream row(line);
            unsigned long uid,cid,pool,anchor;
            row>>uid>>cid>>pool>>anchor;
            if(!row || cid>=8)throw std::runtime_error("Invalid input header");
            std::vector<unsigned long> ps(250);
            for(auto &p:ps)row>>p;
            if(!row || ps[0]!=2 || !std::is_sorted(ps.begin(),ps.end()) ||
               std::adjacent_find(ps.begin(),ps.end())!=ps.end())throw std::runtime_error("Invalid union");
            for(auto p:ps)if(p>60000 || !prime[p])throw std::runtime_error("Input value is not prime");
            if(!input_seen.insert(ps).second)throw std::runtime_error("Repeated input union");
            ++unions_started;
            std::mt19937_64 rng(seed+uid*1000003UL);
            std::vector<int> order;
            for(int j=1;j<250;++j)order.push_back(j);
            std::shuffle(order.begin(),order.end(),rng);
            std::vector<int> P={0},Q;
            for(int j=0;j<249;++j)(j<124?P:Q).push_back(order[j]);
            Mask mask{};for(auto j:P)flip(mask,j);
            mpz_class K=1,H=0;
            for(auto p:ps){H=H*p+K;K*=p;}
            mpz_class K2=K*K,X=0;
            std::vector<mpz_class> weight;
            for(auto p:ps)weight.push_back(K/p);
            for(auto j:P)X+=weight[j];
            std::set<Mask> seen;
            auto bump=[&](std::uint64_t Counts::*field){++(total.*field);++(by_config[cid].*field);};
            for(unsigned long trial=0;trial<steps;++trial) {
                if((trial&1023)==0) {
                    mpz_class independent_X=0;
                    for(int j=0;j<250;++j)if(selected(mask,j))independent_X+=weight[j];
                    if(independent_X!=X)throw std::runtime_error("Reciprocal-numerator update invariant failed");
                    auto now=Clock::now();
                    double elapsed=std::chrono::duration<double>(now-start).count();
                    if(elapsed>=budget){plan_complete=false;stop=true;break;}
                    if(std::chrono::duration<double>(now-heartbeat).count()>=10) {
                        std::cerr<<"progress exact_core_pairs="<<total.checked<<" unions_finished="<<unions_finished
                                 <<" seconds="<<elapsed<<'\n'<<std::flush;heartbeat=now;
                    }
                }
                if(trial) {
                    int ip=1+rng()%124,iq=rng()%125;
                    int a=P[ip],b=Q[iq];
                    X+=weight[b]-weight[a];flip(mask,a);flip(mask,b);std::swap(P[ip],Q[iq]);
                }
                bump(&Counts::proposals);
                if(!seen.insert(mask).second){bump(&Counts::duplicates);continue;}
                int population=0;for(auto x:mask)population+=__builtin_popcountll(x);
                if(population!=125 || !selected(mask,0))throw std::runtime_error("Cardinality invariant failed");
                bump(&Counts::checked);
                mpz_class Y=H-X,den=K2-X*Y;
                if(den<=0){bump(&Counts::no_positive);if(den==0)bump(&Counts::equal_one);continue;}
                mpz_class num=X*K;
                if(num<2*den){bump(&Counts::below_two);continue;}
                mpz_class r,rem;
                mpz_tdiv_qr(r.get_mpz_t(),rem.get_mpz_t(),num.get_mpz_t(),den.get_mpz_t());
                auto witness=[&](bool is_integer,int gmp_status) {
                    std::vector<unsigned long> vp,vq;
                    for(int j=0;j<250;++j)(selected(mask,j)?vp:vq).push_back(ps[j]);
                    mpz_class g,n,d;mpz_gcd(g.get_mpz_t(),num.get_mpz_t(),den.get_mpz_t());n=num/g;d=den/g;
                    std::ostringstream s;
                    s<<"{\"union_id\":"<<uid<<",\"config\":"<<cid<<",\"pool_size\":"<<pool
                     <<",\"anchor_count\":"<<anchor<<",\"P\":"<<array_json(vp)<<",\"Q_core\":"<<array_json(vq)
                     <<",\"required_r_numerator\":\""<<n<<"\",\"required_r_denominator\":\""<<d
                     <<"\",\"floor_required_r\":\""<<r<<"\",\"integer\":"<<(is_integer?"true":"false")
                     <<",\"gmp_primality_code\":"<<gmp_status<<'}';return s.str();
                };
                if(r>best[cid].floor){best[cid].floor=r;best[cid].json=witness(rem==0,-1);}
                if(rem!=0){bump(&Counts::noninteger);continue;}
                bump(&Counts::integers);
                if(mpz_fits_ulong_p(r.get_mpz_t()) && std::binary_search(ps.begin(),ps.end(),r.get_ui())) {
                    bump(&Counts::reused);continue;
                }
                int status=mpz_probab_prime_p(r.get_mpz_t(),50);
                if(!status){bump(&Counts::composite);continue;}
                bump(&Counts::probable);candidates.push_back(witness(true,status));
            }
            if(stop)break;
            ++unions_finished;
        }
        if(total.checked!=total.no_positive+total.below_two+total.noninteger+total.integers ||
           total.integers!=total.reused+total.composite+total.probable ||
           total.proposals!=total.checked+total.duplicates)throw std::runtime_error("Counter invariant failed");
        double elapsed=std::chrono::duration<double>(Clock::now()-start).count();
        std::ostringstream s;s.precision(9);
        s<<"{\n\"method\":\"Exact rational completion after sampled balanced random swaps\",\n"
         <<"\"P_size\":125,\"Q_core_size\":125,\"Q_completed_size\":126,\n"
         <<"\"seed\":"<<seed<<",\"steps_per_union\":"<<steps<<",\"unions_started\":"<<unions_started
         <<",\"unions_finished\":"<<unions_finished<<",\"sample_plan_completed\":"<<(plan_complete?"true":"false")
         <<",\"elapsed_seconds\":"<<elapsed<<",\n\"counts\":"<<counts_json(total)<<",\n\"per_config\":[";
        for(int j=0;j<8;++j)s<<(j?",":"")<<"{\"config\":"<<j<<",\"counts\":"<<counts_json(by_config[j])
                                  <<",\"largest_floor_example\":"<<best[j].json<<'}';
        s<<"],\n\"probable_prime_candidates\":[";
        for(size_t j=0;j<candidates.size();++j)s<<(j?",":"")<<candidates[j];
        s<<"],\n\"scope_note\":\"Anchored, dependent sampling; not exhaustive. Distinct core pairs counted exactly within distinct input unions. No upper bound imposed on the calculated missing denominator. A probable prime requires independent certification before any solution claim.\"\n}\n";
        std::ofstream out(output);if(!out)throw std::runtime_error("Cannot create output");out<<s.str();
        if(!out)throw std::runtime_error("Cannot write output");
        std::cout<<s.str()<<std::flush;
    }catch(const std::exception&e){std::cerr<<e.what()<<'\n';return 1;}
}
