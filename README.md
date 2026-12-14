# Adaptive splicing and one-work-tape time lower bounds for MCSP

Dmitry Khanukov · Research preprint for review · v0.2.0 · 14 December 2026

[Paper (PDF)](paper.pdf) · [LaTeX](paper.tex) · [Theorem statements](Asymptotic.lean) · [Dependency audit](Audit.lean) · [Replay log](REPLAY.txt) · [Related work](REVIEW.md)

## Verified result

Let N = 2ⁿ. A finite-state nondeterministic machine has a separate one-way read-only input and one two-way, initially blank binary work tape. It accepts exactly the truth tables with AND/OR/NOT circuit size at most S at this length. For n ≥ 1, at most N states and

    2²¹ n³ ≤ S    and    64 n S ≤ N,

there exists an accepted truth table for which **every** accepting path of length t satisfies

    N S < 2²² n³ t.

The declaration [Adaptive.mcsp](Main.lean) proves the finite statement. It requires no rank conjecture, unproved generator or assumed splicing property. The correctness premise means equality of the machine's acceptance set and the defined YES set at this length. The two eventual theorems quantify over a fixed machine and any bijective address order.

| Threshold | Bound proved in Lean | Declaration |
|---|---|---|
| S = ⌊2^(μn)⌋, fixed real 0 < μ < 1 | Ω(NS/n³) | Adaptive.exponential |
| S = n⁷ | Ω(Nn⁴) | Adaptive.polynomial |

[Adaptive.formalTail](Main.lean) bounds the fast fraction of polynomial coefficient seeds by 1/N. The distribution can have repeated words. It need not be uniform over YES. No statement about bounded error, unrestricted machines or P versus NP follows.

## Reproduction

Use Linux, Git, Bash, elan with Lean 4.19.0, Python 3.11+ and sha256sum. From the repository root run

    bash cache.sh
    bash verify.sh

The first command obtains the relevant mathlib binary cache. The locked mathlib revision is c44e0c8ee63ca166450922a373c7409c5d26b00b. Dependencies require network access on first use. The second builds every project module, inspects eleven dependency reports and runs the five original finite regressions. Only propext, Classical.choice and Quot.sound are allowed in those reports. The inspected Lean source is the proof artifact. Python examples and stored logs serve as checks. A clean project build was run with a shared dependency cache. Use Tectonic 0.17.0 on paper.tex to regenerate the paper.

## Proof map

1. [Machine](Machine.lean) gives operational semantics, conservation of consumed coordinates and donor replay at each transition.
2. [Counting](Counting.lean) bounds unions of bad records and constructs an injection of independent block choices into accepted words.
3. [Partition](Partition.lean) derives the offset, local epochs and switch budget. [Encoding](Encoding.lean) packs and decodes event data.
4. [Finite](Finite.lean) proves normalization and the general finite tail bound.
5. [Circuit](Circuit.lean) defines Boolean wire stores and counts reachable tables. [Arithmetic](Arithmetic.lean) compiles power-basis field arithmetic. [Source](Source.lean) proves independence by interpolation and YES membership by Horner evaluation.
6. [Main](Main.lean) instantiates the numerical constants. [Asymptotic](Asymptotic.lean) proves both eventual results. [Transfer](Transfer.lean) characterizes YES and states a separate reduction for future circuit improvements.

## Scope of the archive

The earlier [stronger proposal](PAPER.md) and [research notes](Derivations.md) are supplements. Their Ω(NS/n) and Ω(Nn⁵ log n) bounds, optimal-independence claim and auxiliary barriers are outside the verified theorem. The old Splice.lean contains independent preliminary lemmas. The main proof does not import it.

The work used substantial AI assistance. Independent mathematical review, priority assessment, author sign-off and license selection remain open. No DOI is assigned here. See [Deposit notes](DEPOSIT.md).
