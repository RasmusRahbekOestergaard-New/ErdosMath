# How to submit the two new sequences to the OEIS

## 1. Before submitting
1. Search https://oeis.org once more for each data line below (paste the first 10 terms, and also a middle
   chunk such as `43, 43, 43, 83, 751`). If anything matches, stop and compare definitions.
2. Make an OEIS account: https://oeis.org/wiki/Special:RequestAccount (real name required; approval can take a day).

## 2. Submitting
- Log in, go to https://oeis.org/Submit.html, choose "new sequence", and copy each field below into the form
  (one sequence at a time). The `%X` letters show which form field each part belongs to.
- An editor reviews it (usually days to a few weeks) and may ask questions or edit the wording. Reply on the
  draft page (oeis.org/draft/Annnnnn). Be ready to explain how the terms were verified.
- Cross-references: after the A-numbers are assigned, it is good form to add each new sequence to the other's
  %Y line, and to propose a %Y link in A060427.

## 3. Sequence 1: superfactorials

%N Smallest prime p such that some residue occurs n times among the superfactorials 1!, 1!*2!, ..., 1!*2!*...*(p-1)! (mod p).

%S 2, 5, 7, 11, 43, 43, 43, 83, 751, 1163, 1303, 2543, 24103, 31147, 31387, 31387, 31387, 31387, 31387, 937171

%O 1,1

%C Superfactorial analog of A060427 (with n counting equal values rather than intervals).

%C For a prime p == 3 (mod 4), write S(m) = A000178(m) mod p. Then S(p-2-m) == S(m) (mod p) for exactly half of the m in 1..p-3, so about half of all residues occur in equal pairs; for p == 1 (mod 4) the ratio S(p-2-m)/S(m) is a square root of -1 and never 1. Proof sketch: S(p-2-m)/S(m) is the product of k! for m < k < p-1-m; pairing k with p-1-k and using k!(p-1-k)! == (-1)^(k+1) (Wilson's theorem) leaves ((p-1)/2)! times a sign, and ((p-1)/2)!^2 == (-1)^((p+1)/2). This explains why every term from a(3) on is == 3 (mod 4). For p == 3 (mod 4), the sign of ((p-1)/2)! is determined by the class number of Q(sqrt(-p)) (Mordell, 1961).

%C Terms a(1)..a(20) were found by an exhaustive search of all primes below 10^7 (so a(21) > 10^7), using two independent programs (C and Python) that agree on every prime below 3000 and on each listed term. The PARI and Python programs below reproduce the first terms.

%e a(7) = 43: modulo 43, the seven superfactorials S(m) = A000178(m) with m = 3, 11, 15, 26, 30, 36, 38 are all == 12, and no smaller prime has a residue occurring seven times. Note the pairs m + m' = 41 = p - 2: (3, 38), (11, 30), (15, 26).

%o (PARI) a(n) = forprime(p=2, oo, my(c=Map(), f=1, s=1, mx=0, k); for(m=1, p-1, f=f*m%p; s=s*f%p; if(!mapisdefined(c, s, &k), k=0); k++; mapput(c, s, k); mx=max(mx, k)); if(mx>=n, return(p)));

%o (Python)
%o from sympy import nextprime
%o def a(n):
%o     p = 2
%o     while True:
%o         f = s = 1; c = {}
%o         for m in range(1, p):
%o             f = f*m % p; s = s*f % p; c[s] = c.get(s, 0) + 1
%o         if max(c.values()) >= n: return p
%o         p = nextprime(p)

%Y Cf. A000178, A060427, <<HYPER_A>>.

%K nonn,more

%A <<YOUR NAME>>, Dec <<DD>> 2026

## 4. Sequence 2: hyperfactorials

%N Smallest prime p such that some residue occurs n times among the hyperfactorials 1^1, 1^1*2^2, ..., 1^1*2^2*...*(p-1)^(p-1) (mod p).

%S 2, 3, 7, 17, 17, 79, 79, 1013, 2381, 28051, 45943, 75679, 849143, 1283179

%O 1,1

%C Hyperfactorial analog of A060427 (with n counting equal values rather than intervals).

%C Terms a(1)..a(14) were found by an exhaustive search of all primes below 3*10^6 (so a(15) > 3*10^6), using two independent programs (C and Python) that agree on every prime below 3000 and on each listed term. The PARI and Python programs below reproduce the first terms.

%e a(3) = 7: modulo 7, H(m) = A002109(m) takes the values 1, 4, 3, 5, 1, 1 for m = 1..6, so 1 occurs three times; no smaller prime has a residue occurring three times.

%o (PARI) a(n) = forprime(p=2, oo, my(c=Map(), s=1, mx=0, k); for(m=1, p-1, s=s*Mod(m, p)^m; my(v=lift(s)); if(!mapisdefined(c, v, &k), k=0); k++; mapput(c, v, k); mx=max(mx, k)); if(mx>=n, return(p)));

%o (Python)
%o from sympy import nextprime
%o def a(n):
%o     p = 2
%o     while True:
%o         s = 1; c = {}
%o         for m in range(1, p):
%o             s = s*pow(m, m, p) % p; c[s] = c.get(s, 0) + 1
%o         if max(c.values()) >= n: return p
%o         p = nextprime(p)

%Y Cf. A002109, A060427, <<SUPER_A>>.

%K nonn,more

%A <<YOUR NAME>>, Dec <<DD>> 2026
