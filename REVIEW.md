# Review of scope and related work

14 December 2026 · Version 0.3.0

## Assessment

The result is suitable for circulation as a theory preprint with a machine-checked proof. Its strongest candidate contributions are the local use of marginals only for records shorter than their projections, the resulting aligned-row construction, and the explicit lower-tail theorem in a model with independent input and work heads. The combination yields a superlinear bound even for the polylogarithmic threshold (log₂ N)⁷. This parameter regime is particularly informative because the exponential-threshold theorem alone says nothing about it.

The claim is limited to exact recognition with one read-only one-way input and one two-way binary work tape. The binary-order theorem improves the elementary bound of version 0.2.0 by a factor of order n² for fixed positive μ and n log n at S = n⁷. The earlier bound remains available for arbitrary address permutations. The measured quantity is the shortest accepting time on a YES input. Neither a uniform distribution over YES nor a single hard input common to all machines is asserted.

## Comparisons

| Source | Result or method | Relation to this proof |
|---|---|---|
| [Cheraghchi, Hirahara, Myrisiotis and Yoshida, STACS 2021](https://doi.org/10.4230/LIPIcs.STACS.2021.23), Theorem 16 | Separate one-way input. Excludes randomized two-sided-error time N^(2(μ′−o(1))) for 1/2 < μ′ < μ < 1 with short oracle queries. | The exponent 1+μ is larger than 2μ for every fixed μ < 1. The new proof is for exact acceptance. Their error and oracle guarantees are separate strengths. |
| [CHMY full version](https://eccc.weizmann.ac.il/report/2020/103/revision/1/download/), Lemma 19 and Theorem 31 | Decomposition into read-once branching programs and a local k-wise independent generator. Corollary 39 uses a generator fooling all components with sufficiently small error. | Here donors match one local record each. Their projections can be combined into distinct accepted inputs. Only records with price below projection size need a marginal bound. |
| [Quantavane announcement, 12 December 2026](https://quantavane.com/results/new/one-tape-mcsp-lower-bound/) | Reports N^(1+μ) for nondeterministic machines with the input initially on the sole tape, for each μ in (0,1). Circuit inputs remain hypotheses in the described Lean checks. | The reported numerical bound saves a logarithmic factor. A lower bound in the loaded-tape model by itself does not imply a bound with an additional independently moving input head. We assessed the announcement alone. |
| [One-Tape Threshold Transfer, rStation](https://rstation.ai/problems/p_vs_np/papers/2), Theorem 3.1 | Tradeoff between time and the size of the YES image of an exact deterministic materializer. | This is a reduction problem. Our quantifiers are over nondeterministic recognizers of MCSP at one threshold. |
| [McKay, Murray and Williams, STOC 2019](https://doi.org/10.1145/3313276.3316396), as discussed in CHMY Appendix A | Hardness magnification relates certain lower bounds at small thresholds to major separations. | Our exponent 1+μ approaches one as μ approaches zero. We do not obtain the required threshold-independent exponent gap. |

## What to review independently

1. Check that the target model matches the intended theorem. The work tape is semi-infinite with reflection, and the input sees a persistent end marker. No simulation of a different machine convention is part of the proof.
2. Check the handling of stalled observations at task changes, the agreement of the consumed sets, and the independence of choices of donors. In particular a record includes the current input symbol.
3. Check the counting order. The probability bound refers to an unconditioned fixed projection. The set of fast seeds may depend on the machine. Rarity is summed by color and code length.
4. Check the distinction between uniformity on K rows and full KP-wise independence, and between fixed-seed wiring and a circuit taking the seed as input. The historical bilinear-rank and sharpness proposals are not used.
5. Compare any full competing manuscript when available. An indexed search and a formal proof cannot establish historical priority, peer review or journal acceptance.
