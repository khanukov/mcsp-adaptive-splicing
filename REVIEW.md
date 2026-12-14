# Review of scope and related work

14 December 2026 · Preprint v1.0.2

## Assessment

The contributions examined here are the local use of marginals only for records shorter than their projections, the resulting aligned-row construction, and the explicit lower-tail theorem in a model with independent input and work heads. The combination yields a superlinear bound even for the polylogarithmic threshold (log₂ N)⁷. This parameter regime is particularly informative because the exponential-threshold theorem alone says nothing about it.

The claim is limited to exact recognition with one read-only one-way input and one two-way binary work tape. The binary-order theorem improves the elementary bound of version 0.2.0 by a factor of order n² for fixed positive μ and n log n at S = n⁷. The earlier bound remains available for arbitrary address permutations. The measured quantity is the shortest accepting time on a YES input. Neither a uniform distribution over YES nor a single hard input common to all machines is asserted.

## Comparisons

| Source | Result or method | Relation to this proof |
|---|---|---|
| [Cheraghchi, Hirahara, Myrisiotis and Yoshida, STACS 2021](https://doi.org/10.4230/LIPIcs.STACS.2021.23), Theorem 16 | Separate one-way input. Excludes randomized two-sided-error time N^(2(μ′−o(1))) for 1/2 < μ′ < μ < 1 with short oracle queries. | The exponent 1+μ is larger than 2μ for every fixed μ < 1. The present proof covers exact acceptance. Their error and oracle guarantees are separate strengths. |
| [CHMY full version](https://eccc.weizmann.ac.il/report/2020/103/revision/1/download/), Lemma 19 and Theorem 31 | Decomposition into read-once branching programs and a local k-wise independent generator. Corollary 39 uses a generator fooling all components with sufficiently small error. | Here donors match one local record each. Their projections can be combined into distinct accepted inputs. Only records with price below projection size need a marginal bound. |
| [Arhan Canli, Theorem A](https://github.com/arhancanli/quantavane-onetape-mcsp/blob/2c3eb4adba4aa329d02ec6fdf41df106e6c9da0a/note/onetape-mcsp.pdf), 21 November 2026. [Announcement](https://quantavane.com/results/new/one-tape-mcsp-lower-bound/) and revised manuscript dated 12 December 2026. | The manuscript gives Ω(NS log S) for fixed state count when S/n tends to infinity and S log S ≤ N/8. For S = 2^⌊μn⌋ this is Ω(N^(1+μ) log N). | One head reads and writes the tape initially holding the input. The bound does not directly apply to independent heads. [The Lean theorem](https://github.com/arhancanli/quantavane-onetape-mcsp/blob/2c3eb4adba4aa329d02ec6fdf41df106e6c9da0a/lean/OneTapeMCSP.lean) checks a general splice-counting argument. The circuit application is on paper. |
| [Tom Thistlethwaite, Theorems 1 and 2](https://github.com/cubicexpression/one-tape-mcsp-lean/blob/d180ebbdd7ab4cb47267519ec069c0de32581879/paper.pdf), 2026 | For fixed rational 0 < μ < 1 and S = ⌊N^μ⌋, simultaneous multi-window splicing gives Ω(NS/n²). The stronger Ω(NS) uses a multiplication rank bound derived in Section 5 from external results. | This is the closest comparison for exact recognition with separate input. [The Lean statements](https://github.com/cubicexpression/one-tape-mcsp-lean/blob/d180ebbdd7ab4cb47267519ec069c0de32581879/OneTapeMCSP/Main.lean) make the rank input explicit for the stronger bound. Here Ω(NS/n) is proved without that input. |
| [McKay, Murray and Williams, STOC 2019](https://doi.org/10.1145/3313276.3316396), as discussed in CHMY Appendix A | Hardness magnification relates certain lower bounds at small thresholds to major separations. | Our exponent 1+μ approaches one as μ approaches zero. We do not obtain the required threshold-independent exponent gap. |

## How the closest results compare

For fixed rational μ, the numerical bounds satisfy NS/n² < NS/n < NS for n > 1. Thistlethwaite's stronger bound is a mathematical result claimed in the manuscript. Its [Lean statement](https://github.com/cubicexpression/one-tape-mcsp-lean/blob/d180ebbdd7ab4cb47267519ec069c0de32581879/OneTapeMCSP/Main.lean) explicitly assumes binary bilinear rank at most 8B for multiplication in degree B = 2 · 3ʳ for every r ≥ 0. An axiom audit alone would miss that premise. The comparison here uses the manuscript and theorem signatures, without independently replaying either external Lean project or validating the rank derivation.

Thistlethwaite uses a [two-way infinite tape with a finite alphabet](https://github.com/cubicexpression/one-tape-mcsp-lean/blob/d180ebbdd7ab4cb47267519ec069c0de32581879/OneTapeMCSP/Machine.lean). One extra track suffices to mark the boundary of our semi-infinite binary tape. His [circuits](https://github.com/cubicexpression/one-tape-mcsp-lean/blob/d180ebbdd7ab4cb47267519ec069c0de32581879/OneTapeMCSP/Circuits.lean) lack primitive constants. For n ≥ 1 and S ≥ 2, propagating constants eliminates them without extra gates for a nonconstant output. A variable and its negation produce either constant in two gates. Finite exceptions can be handled directly by a fixed decider.

The features to compare separately are the finite window in (n,S), the explicit probability bound for a common source and the case S = n⁷. A fixed-exponent asymptotic statement alone does not settle that case. Whether another proof adapts to these parameters needs a separate argument. We make no priority claim.

## What to review independently

1. Check that the target model matches the intended theorem. The work tape is semi-infinite with reflection, and the input sees a persistent end marker. No simulation of a different machine convention is part of the proof.
2. Check the handling of stalled observations at task changes, the agreement of the consumed sets, and the independence of choices of donors. In particular a record includes the current input symbol.
3. Check the counting order. The probability bound refers to an unconditioned fixed projection. The set of fast seeds may depend on the machine. Rarity is summed by color and code length.
4. Check the distinction between uniformity on K rows and full KP-wise independence, and between fixed-seed wiring and a circuit taking the seed as input.
5. Compare the input model and parameter range with those of any subsequent full manuscript. Lean checks the formal statements and proofs. Evaluating novelty and priority requires independent comparison with the literature.
