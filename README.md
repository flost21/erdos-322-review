# Four fourth powers and truncated contact

**R1 · 15 December 2026 · AI-generated draft for mathematical review.**
“Jinli” is the AI byline used in the notes. An OpenAI assistant
developed the argument, wrote the draft and prepared the checks. A second AI reviewed
an earlier version and the revision. No independent human verification or peer review
is claimed. Hosting this draft does not imply authorship or endorsement.

[Read the 14-page draft](./FourFourthPowers-r1.pdf) · [TeX](./FourFourthPowers-r1.tex) · [Local Lean lemma](./Local322.lean)

## What would follow?

For a positive integer $n$, count **all ordered positive integer** solutions to

$$x_1^4+x_2^4+x_3^4+x_4^4=n.$$

Taking the rational-point case of **Theorem A** of [V] below as an input, the draft
proposes that for every $\varepsilon>0$ there is a constant $C_\varepsilon$ such
that this count is at most $C_\varepsilon n^\varepsilon$ for every $n$.
The argument would also work with four summands of fixed degree divisible by four.

This would rule out more than $n^c$ such representations infinitely often for any
fixed $c>0$ at $k=4$: take $\varepsilon=c/2$. It addresses the
[question in Erdős #322](https://www.erdosproblems.com/322) at that exponent.
It does **not** give an asymptotic, settle all exponents, or constitute a benchmark submission.

[Davidson and Wooley, v1](https://hexagonmath.org/2612.01182v1) give, under weak
Bombieri–Lang, a mean-value bound and a pointwise bound away from a fixed
hypersurface. Here the proposed bound **includes** the exceptional representations
at exponent four, and uses the stronger input [V]. No priority claim is made.

## Three places to try to break the argument

1. **Escaping a moving exceptional locus (pp. 4–6, especially Lemma 4).**
   Choose a family containing exponentially many points with minimal fiber dimension.
   After recording a partial tuple as extra parameters, can the forbidden last
   points still carry exponential mass? Check the generic dimension drop on the
   *new* base and the height cost of the lifts.
2. **The surface case (pp. 7–9, Lemma 5).** Does the lack of boundary points
   over a quadratic extension of the local field force nonnegative log Kodaira
   dimension? In particular, check the descent of the single putative horizontal
   section in the irregular case, and passage from a local realization of the
   generic pair to the relative product.
3. **Uniformity in the number of factors (pp. 3 and 9–12, Lemma 6).** A prime
   meeting multiple components must be charged only once. Does a shared lifted
   residue at a further good prime give the claimed exceptional height, with all
   bad primes fixed before the tuple is chosen? Check that the boundary coefficient
   stays independent of the number of factors while the diagonal coefficient grows.

A useful objection identifies the first unsupported implication by page and hypothesis.
A reference to an existing result covering the same exceptional locus is equally useful.

## Where the formal checks stop

- **Input [V].** OpenAI, [Vojta's conjecture and strong Bombieri–Lang](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf),
  Theorem A. Compare [the formal statement](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Main.lean)
  and [the definitions of Hit and count](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Statements.lean)
  with p. 3. The [external verification report](https://math.mit.edu/~drew/vojta/)
  documents both successful checks and a comparator mismatch for the upstream
  challenge. Those checks do not cover this deduction.
- **Local fact only (p. 2).** `Local322.lean` proves that four fourth powers
  summing to zero in the quadratic algebra over $\mathbb Q_2$ with $i^2=-1$
  have all coordinates zero. It works with real parts modulo 32 after scaling.
  The short proof in the PDF uses a different calculation, modulo $(1+i)^5$.
- **Global argument.** The deduction from [V], including the three steps above,
  is a mathematical draft. It has **not** been formalized in Lean.

## Reproduce the local checks

For an elementary check of the residue calculation on p. 2, run
`python check_residues.py` with Python 3.9+ (standard library only).
It checks all 983,040 ordered residue tuples with at least one unit.
Scaling a hypothetical nonzero solution and interpreting the reduction in
the local field are separate steps; see p. 2.

For the Lean lemma, use Lean 4.33.1 and
[mathlib v4.33.1](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474).
From the root of that mathlib checkout with its dependencies and build cache ready,
pass the path to the file in this snapshot:

```sh
lake env lean /path/to/erdos-322-review/Local322.lean
```

Expected output from `#print axioms`:

```text
'QuarticLocal.fermat_four' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The TeX source is self-contained apart from standard LaTeX packages. To build
a fresh PDF outside the snapshot, copy the TeX file into a scratch directory
and run `tectonic FourFourthPowers-r1.tex` there. The PDF checksum identifies
the supplied file, not a byte-for-byte reproducible typesetting run.

From the snapshot root, `sha256sum -c SHA256SUMS` verifies the supplied files
on systems with GNU coreutils.
