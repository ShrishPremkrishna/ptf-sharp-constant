# Average sensitivity of polynomial threshold functions at fixed degree

Shrish Premkrishna · December 29, 2026

[Paper (PDF)](paper/sharp.pdf) · [LaTeX source](paper/sharp.tex) · [Paper and Lean statements](claims.md)

How many edges of the cube can a polynomial cut? On the uniform sign cube let $f=\mathrm{sgn}p$, taking sign $+1$ at zero. Its average sensitivity is the expected number of bits whose reversal changes $f$. Equivalently, it is the number of edges with different endpoint signs divided by $2^{n-1}$.

**Theorem.** For every fixed degree $d$, the largest average sensitivity of a polynomial threshold function of degree at most $d$ on $n$ bits is

$$
\left(d\sqrt{2/\pi}+o_d(1)\right)\sqrt n
\qquad (n\to\infty).
$$

This settles the leading constant at fixed degree and proves the upper bound of [Chapman's Conjecture 4.1](https://arxiv.org/abs/2108.02288) in that limit. The proof gives no effective rate and no conclusion for growing degree. At some finite dimensions other examples exceed the symmetric one by a lower-order amount.

AI systems found the argument, consulted the literature, and wrote the paper and the Lean source. AI referees checked the argument. No person has checked it, and it has not been peer reviewed. Lean 4.33.1 has checked the complete formal proof: on December 29, 2026 a clean build of all 175 modules and the imported dependency passed, and both main theorems depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`. On December 30, 2026 the independent checkers nanoda and con-leche accepted the proof of both main theorems with everything it uses, and con-leche refused an altered statement.

**The proof in short.** For even $n$, the sign of $(\sum x_i)^2-1$ changes on both sides of the middle layer. On division by $n$ the two roots coalesce. The limiting square has constant sign. To retain both crossings, the proof counts roots with multiplicity. It uses random restrictions to find slices close to polynomials of one linear form. A derivative sign shared across coordinates of similar weight controls sensitivity near each root. An imaginary displacement separates the crossings for a Gaussian comparison, which bounds the average cost of the slices. The [overview](paper/overview.tex) is on page 3 of the PDF.

**Context.** [O'Neil](https://doi.org/10.1016/0012-365X(71)90025-2) determined the maximum for $d=1$. Gotsman and Linial conjectured that the symmetric threshold cutting the middle layers is extremal. We use the formulation in [Chapman, Conjecture 1.1](https://arxiv.org/abs/2108.02288). Chapman’s Theorem 1.1 gives examples above the symmetric value for odd $n\ge5$ at $d=2$ and for $n\ge7$ when $3\le d\le n-3$. Chapman then conjectured (Conjecture 4.1) that the cost is at most $d$ times the linear maximum.

Independently, [Kim, Maldonado and Wellens](https://arxiv.org/abs/1709.06650) gave quadratic examples for odd $n\ge5$ with ratio $1+1/(8n)+O(n^{-2})$ to the symmetric value. For a graph supporting the quadratic terms, the upper bounds $\sqrt{2/\pi}\sqrt{\chi n}+O(\chi)$ and $\sqrt{\chi_f n}$ already give the required upper constant if the chromatic number $\chi$ is at most four or the fractional chromatic number $\chi_f$ is at most $8/\pi$. [Wu and Peng](https://zenodo.org/records/24616485) give the exact symmetric bound for quadratic thresholds at even $n\ge4$ that are invariant under permutations of a block of $n-3$ coordinates.

[Kane’s rotation argument](https://arxiv.org/abs/0912.2709) gives the sharp Gaussian surface-area bound $d/\sqrt{2\pi}$. [Kane’s restriction method](https://doi.org/10.1007/s00037-014-0086-z) gives $\sqrt n(\log n)^{O_d(1)}$ on the cube for fixed degree. The induction here refines the [derivative-sign argument of Diakonikolas, Raghavendra, Servedio and Tan](https://arxiv.org/abs/0909.5011). For the indicator of $p\ne0$, [Grebennikov, Theorem 1.7](https://arxiv.org/abs/2610.08708) gives $(\sqrt{2\pi}+O(1/n))d\sqrt n$.

**Input A.** The external estimate is $\mathrm{AS}(\mathrm{sgn}p)\le A_d\sqrt n$. [OpenAI’s preprint dated 25 September 2026](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Average-Sensitivity-of-Polynomial-Threshold-Functions-September-25-2026/main.pdf) gives $A_d=8d$. [Nikita Lebedev’s December 2026 paper and Lean development](https://github.com/NLebedev/ptf-sensitivity/tree/a03d2eb2a3ac7976c3a63b5fe6e71f836c98d074) give $A_d=5d/\sqrt{2\pi}$. Both papers are unrefereed preprints.

Other coefficients multiplying $d\sqrt n$ include [3.83](https://zenodo.org/records/23269472) and then [$8/\sqrt{2\pi}$](https://doi.org/10.21203/rs.3.rs-11323154/v1) by Lagdive, Aglave and Damre, $1881/500$ in [Xu’s Lean development](https://zenodo.org/records/24596575) of the October 9 argument, and $6/\sqrt{2\pi}$ by [Niedbala Giraudin](https://hexagonmath.org/pdf/2611.00439v1), formalized by [Max Petersen](https://github.com/mvp593/math/tree/55f332d62d249f4d39a25bc1ff1b1bef1b9c608b).

[The Lean project](lean/lakefile.toml) imports Lebedev’s Apache-2.0 development without modifications. Lebedev’s development adapts Max Petersen’s code and incorporates contributions from OpenAI and others. See the [dependency license](lean/third_party/ptf-sensitivity/LICENSE), [notice](lean/third_party/ptf-sensitivity/NOTICE), [upstream history](https://github.com/NLebedev/ptf-sensitivity/blob/a03d2eb2a3ac7976c3a63b5fe6e71f836c98d074/CHANGES.md) and [conversion to Input A](lean/Sharp/Coarse.lean).

**Formal statements.** [`Sharp.sharp`](lean/Sharp/Result.lean) states that for every fixed natural degree and every positive tolerance, all sufficiently large dimensions admit both a uniform upper bound and a matching witness to that tolerance. [`Sharp.sharp_limit`](lean/Sharp/Result.lean) gives the limit of the normalized supremum. The declarations use the [coordinate and threshold definitions](lean/Sharp/Statement.lean) and the [definition of the supremum](lean/Sharp/Supremum.lean).

**Files and checks.** From this directory run `make pdf` with latexmk and pdfLaTeX. The output is `paper/sharp.pdf`. Run `make check` with Python 3.11 or newer, using only the standard library. It checks the paper and index structure, references and sample identities for restrictions, edge exchanges, meshes, root counts and the symmetric construction. If [`lean/`](lean/) is present it also follows imports from [`Sharp.lean`](lean/Sharp.lean) and looks up the declarations in [the index](claims.md). Set `SHARP_LEAN` to use another copy of that directory. These checks do not compile Lean or certify the proof.

The text is under [CC BY 4.0](LICENSE-PAPER.txt), the Lean code and scripts under the [MIT license](lean/LICENSE). The imported dependency keeps its Apache 2.0 license.
