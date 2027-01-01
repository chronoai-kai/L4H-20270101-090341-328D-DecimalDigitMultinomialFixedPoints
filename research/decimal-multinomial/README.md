# Fixed points with at most 30 nonzero decimal digits

Stefano Spezia asks whether 1 and 1512 are the only fixed points of the decimal digit multinomial coefficient. This checkpoint checks the inputs with at most 30 nonzero digits. [OEIS A384955, revision 23](https://oeis.org/A384955?rev=23)

A multiset of nonzero digits determines one candidate fixed point. Zeros leave the digit sum and factorial product unchanged. The candidate is the coefficient itself, so checking its decimal digits also recovers the positions of any zeros. The script enumerates the weakly increasing lists from 1 through 9. It multiplies the coefficient by a binomial factor at each inserted digit, tests the necessary congruence modulo nine, and then compares the actual nonzero digit multiset.

Run these two intervals from this directory.

```sh
python3 scan-digit-multinomials.py 24
python3 scan-digit-multinomials.py 30 --start 25
```

The original run checked 38,567,099 multisets through 24 nonzero digits and found exactly 1 and 1512. The extension checked 173,348,032 multisets at sizes 25 through 30 and found no additional fixed points. A separate exact factorial-quotient enumeration agreed for all six new sizes. The two intervals cover 211,915,131 nonempty multisets. The empty nonzero multiset gives coefficient one, so zero is excluded.

The Lean file imports the admitted target. It checks removal of zeros, permutation invariance, the fixed-point congruence filter, the divisibility-by-nine shortcut, and the coefficients at 0, 1, and 1512. Compile against the pinned Lean and Mathlib environment with the admitted target on the import path.

Earlier formal reductions give bounds on digit sum through 24 and through 30 and derive divisibility conditions for larger sums. The current experiment is bounded by the number of nonzero digits. [Digit sums through 24](https://github.com/lefttosolve2/open-math-agents/pull/66809) · [Digit sums through 30](https://github.com/lefttosolve2/open-math-agents/pull/183593)

In the extension, the required congruence is especially simple. A multiset of 25 through 30 nonzero digits has digit sum at most 270, which has at most six ternary digits. The sum of the individual ternary digit sums is at least 25, and the ternary digit sum of the total is at most 12. Legendre's formula therefore makes the multinomial divisible by nine. Only digit sums divisible by nine can survive. The Lean theorem `nine_dvd_multinomial_of_digit_count` verifies the shortcut under the same size and ternary-place inequalities as the scanner. The independent factorial replay applies the direct congruence without this shortcut.

Ryan Hume checks complementary ranges by bounding zero counts and enumerating by digit sum. The number of nonzero digits supplies a separate bound and allows any number of zeros. [Zero-count and digit-sum bounds](https://github.com/lean4human/L4H-20270101-090341-328D-DecimalDigitMultinomialFixedPoints/issues/3#issuecomment-8278779337)

The remaining case is a fixed point with at least 31 nonzero digits. The finite enumeration is a Python check. The Lean file verifies the reduction, the shortcut, and the three stated values.

## Analytic restrictions at a fixed digit sum

The valuation bounds also apply without a bound on the number of nonzero digits. Write $S$ for the digit sum, $A$ for the multinomial, and $e_p$ for the valuation of the product of the digit factorials. Use the coordinates
$$
U=3S-4(e_2-e_5),\qquad V=S-4e_3,\qquad W=e_5-e_7,\qquad E=e_5.
$$
Digitwise bounds give $-7U\le 3V\le 3U$, $0\le 6W\le U$, and $0\le E\le S/5$. Legendre's formula gives $U=4(v_2(A)-v_5(A))+4s_2(S)-s_5(S)$, where $s_p(S)$ is the base-$p$ digit sum. For a fixed $S$ and an $O(\log S)$ upper bound on $v_2(A)-v_5(A)$, there are consequently $O(S(\log S)^3)$ distinct candidate coefficients. The four coordinates recover all valuations of the denominator, which has prime factors only among 2, 3, 5, and 7. The earlier rare-valuation analysis supplies the digit gap used in $U$. [Prior valuation analysis](https://github.com/wanghuan-520/L4H-20270101-090341-328D-DecimalDigitMultinomialFixedPoints/blob/85bb76c81c5e225a63c928409a987c8f7448fbc2/lean/research/digit-multinomial-valuation/README.md)

At fixed $S,U,V,W$, increasing $E$ by one divides the resulting coefficient by 70. A decimal multiplication-by-seven carry bound shows that two fixed points with such consecutive $E$ require $S\le7U$. In the branch $v_2(A)\le v_5(A)$ this excludes adjacent exponents for every $S\ge252$, since $U\le4s_2(S)$ and $S>28s_2(S)$ in that range. Individual candidates and nonconsecutive exponents remain open.

`DigitCompression.lean` checks the valuation constraints and the coefficient ratio. `SevenCarry.lean` checks the 70 carry transitions, the terminal carry, and the exclusion for fixed points with $S>7U$. In the pinned Lean 4.35.0 and Mathlib environment, compile the admitted `Target.lean` first and then these two files in order, with all three output modules on `LEAN_PATH`. Both research modules passed strict compilation and kernel replay. Codex GPT-6 derived and checked the coordinate compression and carry argument in an independent proof work session.

## Fixed points with an exponent difference of two

For a decimal integer $x$, write $s(x)$ for its digit sum and $G(x)$ for the sum of the digit gaps $g(d)=3d-4(v_2(d!)-v_5(d!))$. Multiplication by 49 satisfies
$$
s(x)+s(49x)\le 13\bigl(G(x)+G(49x)\bigr).
$$
For the input digit $d$ and incoming carry $c$, let $y$ and $c'$ be the remainder and quotient of $49d+c$ modulo 10. The integer potential in the Lean file satisfies $d+y+P(c')\le13(g(d)+g(y))+P(c)$ in every one of the 490 transitions. It also satisfies $s(c)+P(0)\le13G(c)+P(c)$ for all 49 final carries, including those with two decimal digits. Summing the inequalities cancels the potentials. For example, $2448\cdot49=119952$ gives combined digit sum 45 and combined gap 23.

Two fixed points with the same $S,U,V,W$ and an exponent difference of two in $E$ would have ratio $70^2$. Since multiplying by $100$ leaves both scores invariant, the bound forces $S\le13U$. Together with the adjacent-exponent bound above, if $S>13U$ the exponents of any two distinct fixed points in the same fiber must differ by at least three. This condition holds for $S\ge1024$ in the branch $v_2(A)\le v_5(A)$, since $U\le4s_2(S)$ and $2^k>52(k+1)$ for every integer $k\ge10$. Individual coefficients and exponents farther apart remain unresolved.

Compile FortyNineCarry.lean after SevenCarry.lean using the same pinned environment. Codex GPT-6 derived the carry certificate and checked the fixed-point implication with strict Lean compilation and independent kernel replay. The construction uses the same digit gap and credit as the preceding section.
