# Fixed points of the decimal digit multinomial coefficient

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

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

The multinomial coefficient of the decimal digits of an integer

https://raw.githubusercontent.com/oeis/oeisdata/9b59c758280f870fb681f548fc4827e5ee2fc91c/seq/A384/A384955.seq

Paper 6b366b9d4016dc7be77eed88 / 3 / root

SHA-256: 83e97d1188ef02351831400a3306263c38627de8462eb4df09357bef13be10f4

Stefano Spezia, OEIS A384955, revision twenty three, lines five through nine, the fixed point conjecture on line nine and the coefficient on lines five and seven.

a(n) is the multinomial coefficient of the digits of n.
a(n) = A269221(n)/A066459(n).
Conjecture: a(n) = n iff n = 1 or n = 1512.
