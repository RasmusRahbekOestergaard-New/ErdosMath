import Mathlib.Algebra.BigOperators.Intervals

namespace WilsonFactorials

/-- The hyperfactorial `H(n) = ∏_{k=1}^{n} k^k` (OEIS A002109), with empty product `H(0) = 1`. -/
def hyperFactorial (n : ℕ) : ℕ := ∏ k ∈ Finset.Icc 1 n, k ^ k

end WilsonFactorials
