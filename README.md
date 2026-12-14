# Adaptive splicing for MCSP

Research snapshot v0.1.0 • Dmitry Khanukov • AI-assisted • unreviewed

Start with [the paper](PAPER.md) and [priority review](REVIEW.md). The paper uses an unconditional union bound and a word-dependent offset. [Supplement](Derivations.md) preserves the original fixed-offset entropy proof, variants and exploratory limitations from D2699–D2702. Supplement numbering is independent. The optional barriers have not undergone independent review.

## Replay

Install Lean 4.19.0 and Python 3.11 or later. From this directory run

    bash verify.sh

Splice.lean proves abstract visit composition (replay), right-frontier agreement given the endpoint (frontier), a fiber-count inequality (badMass), a finite union bound and selection (unionHits, goodSeed), and multiplication of projection bounds (volume). For goodSeed take the list of fast seeds, including repetitions. The finite tests are the five original scripts extracted with SHA-256 verification. They test examples including missing endpoint symbols and bilinear identities.

The main theorem is a paper proof. Open Lean work includes extracting visits and boundary invariants from machine steps, coding, connecting the counts to projection fibers and accepted words, field arithmetic, circuit construction, linear rank and asymptotics. No claim of full machine verification.

## Release

The citation file is provisional. Before archiving on Zenodo confirm authorship, license and review status, run the checks on a clean checkout and attach the tagged source archive. No DOI has been reserved. Keep the partial verification notice in the deposit.
