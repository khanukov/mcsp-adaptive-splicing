# Priority and scope • 2026-12-14

| Work | Model and range | Comparison |
|---|---|---|
| [MMW 2019](https://doi.org/10.1145/3313276.3316396), as used in CHMY Appendix A | Conditional simulation for constructible thresholds assuming P = NP | An N times polynomial in S upper bound is compatible with our result. |
| [CHMY 2021](https://eccc.weizmann.ac.il/report/2020/103/revision/1/download/), Thm 15 | Separate one-way input, two-sided error, even short oracle queries. For 1/2 < μ′ < μ < 1 excludes time N^(2(μ′−o(1))). | For fixed μ, 1+μ exceeds 2μ. Our argument needs exact acceptance. Their randomized result remains distinct. |
| [Quantavane announcement](https://quantavane.com/results/new/one-tape-mcsp-lower-bound/), Dec 12, 2026 | Reports nondeterministic N^(1+μ) for every fixed 0 < μ < 1 with input on the sole tape, via crossing sequences. | A separate-input machine can first copy the input and rewind in linear time. A lower bound for that separate-input model thus transfers to loaded tape with compatible alphabet and conventions. Simulating the separate heads in reverse at linear overhead is not supplied. Their reported bound saves a logarithm in the loaded model. Only the announcement was assessed. |
| Present manuscript | Separate input, exact acceptance, shortest witnesses, all fixed μ and n⁷ | Source-specific lower tail through local chunk records, coupled with fixed-coefficient matrix contraction. |

CHMY's rectangle approach and limited independence are relevant predecessors. Here a chunk can span many visits. A donor only shares one local record, so projection sizes are estimated marginally. The interface at a stalled input position is indispensable. Interpolation, matrix tabulation, linear rank and the parity dimension bound are established ingredients. Priority for the particular contraction and for the combined theorem remains open. A search of indexed material cannot certify priority.

Before submission, obtain the competing manuscript, compare CHMY Lemma 19 and Theorem 31 in detail, and seek independent review of the compatibility proof and fixed-seed gate accounting. The model and quantitative tradeoff justify circulating a theory preprint for review. No randomized lower bound, general machine lower bound or P versus NP separation is claimed.
