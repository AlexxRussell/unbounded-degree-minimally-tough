# Unbounded Minimum Degree in Regular 2-Solid Minimally Tough Graphs

**Author:** Alexander J. D. Russell ([ORCID 0009-0005-1759-4460](https://orcid.org/0009-0005-1759-4460))  
**Date:** 30 December 2026  
**GitHub Release:** [v1.0.0](https://github.com/AlexxRussell/unbounded-degree-minimally-tough/releases/tag/v1.0.0)  
**Zenodo DOI:** [`10.5281/zenodo.25807472`](https://doi.org/10.5281/zenodo.25807472)

## Summary

Constructive proof of Hasanvand's Conjecture 4.1 (arXiv:2505.08131): the intersection graph H_k = complement(KG(k(k+1)-1, k)) and its 2-solid doubling G_k = H_k[I_2] are regular, vertex-transitive, minimally tough graphs with unbounded ratio delta/tau (> k/2 and > k, respectively), verified in pure-Std stock Lean v4.37.1 (module mode) and exact Python arithmetic.

## Repository Layout

- `paper/unbounded-degree-minimally-tough.tex` and `paper/unbounded-degree-minimally-tough.pdf`: archival manuscript (30 December 2026).
- `CITATION.cff`, `ZENODO_METADATA.json`, `SHA256SUMS`, `LICENSE`: citation metadata and digests.
- `lean/`: pure-Std stock Lean 4.37.1 (`module` mode) formalization (`4,195` lines across five files), `build.sh`, `crosscheck.sh`, `axioms.txt`, and `receipt.json`.
- `verify/`: deterministic exact-arithmetic Python verifier (`check.py`) and recorded output (`report.json`).

## Acknowledgements and Use of Automated Tools

Automated reasoning tools and large language models were used to assist with proof search, computational verification, manuscript preparation, and formalization. All mathematical definitions, arguments, and statements remain the sole responsibility of the author. Every theorem reported as formally verified was independently checked by the unmodified stock Lean 4.37.1 kernel, `leanchecker -v --fresh`, and `nanoda_bin` using only the standard axioms `propext`, `Classical.choice`, and `Quot.sound` (with the two concrete parameter checks requiring no axioms).

## Licensing

The manuscript and explanatory prose are licensed under CC-BY-4.0. Original verification code and companion data are licensed under the MIT License (see `LICENSE`).
