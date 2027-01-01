# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Fixed points of the decimal digit multinomial coefficient

## Original statement

    For a nonnegative integer $n$ with decimal digits $d_1,\ldots,d_r$, set
    $$a(n)=\frac{(d_1+\cdots+d_r)!}{d_1!\cdots d_r!}.$$
    Use every digit position, including repeated digits, and take $0!=1$. In particular $a(0)=1$.
    
    Is it true for every $n\ge0$ that
    $$a(n)=n\quad\Longleftrightarrow\quad n=1\ \text{or}\ n=1512\,?$$

## Source or original work

    Stefano Spezia states the decimal fixed-point conjecture and computes the value at fifteen hundred and twelve. Later conditional reductions and finite checks leave the general exclusion open.

## Definitions and assumptions

    The input is a nonnegative integer in base ten. Include every digit position. Zero factorial and the empty product are one.
