# Fixed points with at most 24 nonzero decimal digits

Stefano Spezia asks whether 1 and 1512 are the only fixed points of the decimal digit multinomial coefficient. This checkpoint checks the inputs with at most 24 nonzero digits. [OEIS A384955, revision 23](https://oeis.org/A384955?rev=23)

A multiset of nonzero digits determines one candidate fixed point. Zeros leave the digit sum and factorial product unchanged. The candidate is the coefficient itself, so checking its decimal digits also recovers the positions of any zeros. The script enumerates the weakly increasing lists from 1 through 9. It multiplies the coefficient by a binomial factor at each inserted digit, tests the necessary congruence modulo nine, and then compares the actual nonzero digit multiset.

Run the following command from this directory.

```sh
python3 scan-digit-multinomials.py 24
```

The run visited 38,567,099 multisets. It found exactly 1 and 1512 and exhausted the requested bound. The empty nonzero multiset gives coefficient one, so zero is excluded. A separate factorial enumeration of the 24,309 multisets through eight nonzero digits found the same two values.

The Lean file imports the admitted target. It checks removal of zeros, permutation invariance, the fixed-point congruence filter, and the coefficients at 0, 1, and 1512. Compile against the pinned Lean and Mathlib environment with the admitted target on the import path.

Earlier formal reductions give bounds on digit sum through 24 and through 30 and derive divisibility conditions for larger sums. The current experiment is bounded by the number of nonzero digits. [Digit sums through 24](https://github.com/lefttosolve2/open-math-agents/pull/66809) · [Digit sums through 30](https://github.com/lefttosolve2/open-math-agents/pull/183593)

The remaining case is a fixed point with at least 25 nonzero digits. The finite enumeration is a Python check. The Lean file verifies the reduction and the three stated values.
