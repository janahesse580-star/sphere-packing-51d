# Checking a continuous family of comparison values

A search of public issue submissions found a formula applicable in dimension 51 even though the examples skip this dimension. We checked the right side of [PC-11958, Theorem 3, Section 4](https://github.com/H-Freax/physics-commons-submissions/blob/6e0f8cd6c6bd316316657700e5a11faa38f4dea5/PC-11958/submission/solution.md) for **all** permitted radii. The result concerns that particular expression. It does not rely on the validity of the proposed bound, certify the proposal, or limit the underlying method.

**Result.** Its right side exceeds $2\times10^{-7}$ throughout $1<R<2$ in dimension 51. In particular the displayed expression cannot improve the bound in this preprint. Run `python -B -S audit/closed_form.py` at the repository root. The calculation is exact and offline.

## Levenshtein values

Write $L(x)$ for the Levenshtein function at dimension 51, with $x$ the cosine argument. Put $J_j=P_j^{(25,25)}/P_j^{(25,25)}(1)$ and let $s_j$ be its largest zero. We use

$$
x\ge s_j\quad\Longrightarrow\quad
L(x)\ge L(s_j)=D_j=2\binom{50+j}{j}.
$$

For the formulas, intervals, continuity and endpoint values see [Boyvalenkov, Dragnev, Hardin, Saff and Stoyanova, equations (8), (16) and (17)](https://arxiv.org/pdf/1503.07228#page=9). Here is a short way to check the monotonicity used in this implication. Write $P_i$ for the normalized zonal polynomials in dimension 51, distinct from the $J_i$ above. On each defining interval, the formula is a positive multiple of a constant minus one of

$$
\frac{(P_{m-1}-P_m)/(1-x)}{P_m},
\qquad
\frac{(P_m-P_{m+1})/(1-x)}{(P_m+P_{m+1})/(1+x)}.
$$

Cancel the indicated endpoint factors. Each ratio is a constant plus simple fractions with positive residues. For the first ratio the residue at a zero $z$ of $P_m$ is $P_{m-1}(z)/((1-z)P'_m(z))>0$ by interlacing and positive leading coefficients. For the second, $P_m+P_{m+1}$ has a zero at $-1$ and interlaces $P_m$, as seen by evaluating it at the consecutive zeros of $P_m$ and at 1. At the remaining zeros $z$ the residues are

$$
\frac{2(1+z)P_m(z)}{(1-z)(P_m+P_{m+1})'(z)}>0.
$$

Thus each ratio decreases wherever regular. Smoothness on the respective intervals and continuity across endpoints give the asserted monotonicity.

We locate the largest zeros by the recurrence

$$
J_0=1,\qquad J_1=x,\qquad
(j+51)J_{j+1}=(2j+51)xJ_j-jJ_{j-1}.
$$

If all values through $J_j(x)$ are positive, then $x>s_j$. This follows by induction from strict interlacing, since above the largest zero of the preceding polynomial only the last zero remains. The same argument with a negative last value locates a point below that zero. At $x=1/2$, the signs are positive through degree 7 and negative at degree 8. Hence the prescribed index is 7. Direct sign checks give

$$
s_-=\frac{46637378}{10^8}<s=s_7<\frac{46637379}{10^8}=s_+,
\qquad D_7=528771672.
$$

## Lower enclosure for the displayed expression

Define $t=1-(1-s)/R^2$, $v(R)=\max(R/2,1-1/(2R^2))$ and $V=\mathrm{vol}(B^{50}_1)/\mathrm{vol}(B^{51}_1)=51\binom{50}{25}/2^{51}$. The leading term of the comparison is $D_7((1-s)/2)^{51/2}R^{-51}$. Drop the nonnegative $p_A$ contribution. In the $p_B$ contribution the factor $1-R^{-2}$ cancels against $(t-s)/(1-s)$. The power involving $u_r$ becomes $((1+t)/2)^{25}$, since $u_r^2=2(1-t)$. Multiplying by the leading term cancels the remaining square roots. The resulting lower bound is

$$
D_7\left(\frac{1-s}{2}\right)^{25}
\left[
  \frac{\sqrt{(1-s)/2}}{R^{51}}
  +\frac{L(v(R))}{R^{50}}\,V\frac{50}{48}
   \left(\frac{1+t}{2}\right)^{26}J_7(t)^2
\right].
$$

On $[a,b]$ use $s_+$ in the common prefactor, replace the square root by $1/2$, and use $b$ in the two powers of the denominator. Choose $j$ by testing positivity at $v(a)$ and put $L(v(R))\ge D_j$. Use $t_-=1-(1-s_-)/a^2$ in the increasing factors. If $t_-<s_+$ replace the squared polynomial by zero. Otherwise $J_7$ is nonnegative and increasing there, by its factorization above the largest root.

| $a$ | $b$ | $j$ used | Lower estimate rounded down in units of $10^{-15}$ |
| --- | --- | --- | --- |
| 1 | 33/32 | 7 | 248802688 |
| 33/32 | 17/16 | 8 | 484843738 |
| 17/16 | 9/8 | 9 | 2119538496 |
| 9/8 | 5/4 | 11 | 9739210329 |
| 5/4 | 3/2 | 14 | 6776630446 |
| 3/2 | 2 | 22 | 10226936531 |

[The script](../audit/closed_form.py) bisects until the rational lower estimate exceeds the stated threshold. Its degree cap of 22 only weakens a lower estimate if more Jacobi values are positive. The endpoint $R=2$ is used solely as a denominator bound. There is no evaluation of $L(1)$.
