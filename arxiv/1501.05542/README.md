# Formalization of *Mespotine-RLE-basic v0.9* (`arXiv:1501.05542`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of Meo Mespotine, *Mespotine-RLE-basic v0.9 - An overhead-reduced and improved Run-Length-Encoding Method* (`arXiv:1501.05542v1`).

## Source & Attribution

- **Title**: *Mespotine-RLE-basic v0.9 - An overhead-reduced and improved Run-Length-Encoding Method*
- **Author(s)**: Meo Mespotine
- **Copyright**: Copyright © 2015 Meo Mespotine (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1501.05542v1 (`arXiv:1501.05542v1`, submitted 2015-01-20)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode). Note: arXiv's authoritative metadata grants CC BY 3.0, whereas Section 5 of the preprint text mentions CC-BY-SA 3.0 Germany; this formalization relies on the authoritative arXiv CC BY 3.0 license grant.
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

All declarations live inside `namespace Papers.arxiv_1501_05542` and are re-exported from [Papers/arxiv_1501_05542.lean](Papers/arxiv_1501_05542/). All codecs operate on genuinely untagged output streams (`List ℕ`, `List (Fin 256)`, `List Bool`, and `List ℤ`) so that the `Comp_Bit_List` header is mathematically essential for lossless decoding.

| Module | Scope (`arXiv:1501.05542`) | Key declarations |
| :--- | :--- | :--- |
| [Runs.lean](Papers/arxiv_1501_05542/Runs.lean) | Maximal contiguous constant run decomposition | `runs`, `expandRuns`, `IsCanonicalRuns`, `expandRuns_runs`, `runs_expandRuns`, `length_runs_eq_length_iff` |
| [StandardRLE.lean](Papers/arxiv_1501_05542/StandardRLE.lean) | Sections 1 & 2.5: Standard RLE + naive run-omission ambiguity | `standardRLEEncode`, `standardRLEDecode_encode`, `length_standardRLEEncode_le_two_mul`, `boundedStandardRLEDecode_encode`, `naiveOmitSingleEncode_not_injective` |
| [BasicMespotine.lean](Papers/arxiv_1501_05542/BasicMespotine.lean) | Sections 2.1–2.4: basic Mespotine-RLE, `Comp_Bit_List`, optimality & 33-byte threshold | `basicCounter`, `basicCompBitList`, `encodeBasicPayload`, `decodeBasicPayload_encodeBasicPayload`, `length_encodeBasicPayload_optimal`, `length_encodeBasicPayload_le_length`, `basicTotalBytes_lt_iff_savings_ge_33` |
| [LongRunByte.lean](Papers/arxiv_1501_05542/LongRunByte.lean) | Sections 2.5, 3, and 4: byte-level `long_run`, 32-byte file format, bounded-RLE comparison & Rule a.1 analysis | `packCompBitList`, `unpackCompBitList_pack_append`, `encodeByteFile`, `decodeByteFile_encodeByteFile`, `length_encodeBytePayload_optimal`, `length_encodeByteFile_le`, `length_encodeByteFile_eq_add_32_of_isChain`, `longRun_saves_one_byte_per_extra_chunk`, `paperRuleA1Counter_ne_exactSavings`, `paperRuleA1_violates_overhead_bound` |
| [BitLevel.lean](Papers/arxiv_1501_05542/BitLevel.lean) | Section 2.6: bit-level Mespotine-RLE, 7-bit `long_run` & 2-bit overhead | `encodeBit7`, `decodeBitStream_encodeBitStream`, `optimalBitBitList`, `optimalBitBitList_shortRuns`, `length_encodeBitPayload_optimal`, `length_encodeBitStream_le`, `paperBitLongRun_violates_overhead_bound` |
| [Comparisons.lean](Papers/arxiv_1501_05542/Comparisons.lean) | Appendix A.2: Tsukiyama & PackBits comparison and asymptotic worst-case separation | `tsukiyamaDecode_tsukiyamaEncode`, `two_mul_length_tsukiyamaEncode_le`, `length_tsukiyamaEncode_pairs`, `packBitsDecode_packBitsEncode`, `packBits_incompressible_lower_bound`, `mespotine_beats_standard_and_packBits_worst_case` |
| [Examples.lean](Papers/arxiv_1501_05542/Examples.lean) | Sections 1, 2.2–2.6 & Appendix A.1–A.2: all concrete worked examples and benchmarks (1)–(6) | `section1_example_BBBBAAOPPOOOOP`, `section2_example1_AAAABBCCCDB`, `section2_example2_AAABBBAACDAAAABDB`, `section2_5_longRun_examples`, `section2_6_example_160_zeros`, `appendix_benchmark_1`–`appendix_benchmark_6`, `appendix_a2_tsukiyama_packBits_example`, `byteFile_strict_compression_witness` |

## Formalization Notes

The core Mespotine-RLE encoding, decoding, optimality, and constant worst-case overhead claims hold as stated in `arXiv:1501.05542` once two long-run escape-cost formulas in Sections 2.5 and 2.6 are clarified to charge the actual byte/bit width of each escape token rather than its reciprocal:

1. **Section 2.5 Rule a.1 (`arXiv:1501.05542`)**: The preprint specifies subtracting `1/256` from a character's compressibility counter for each multiple of `256` in a run in order to compute exact compression savings under the `long_run` escape scheme. In fact, a run of length $\ell \ge 1$ encoded with chunk bound $B = 255$ (Section 2.5) emits $1 + \lfloor (\ell - 1) / 255 \rfloor$ run bytes (so $2 + \lfloor (\ell - 1) / 255 \rfloor$ bytes total), costing $1$ full byte per continuation escape rather than $1/256$ byte.
   - `Papers.arxiv_1501_05542.paperRuleA1Counter_ne_exactSavings` verifies on a single run of `256` copies of ASCII `'A'` (`65`) that both the floor-division and strict-divisibility readings of Rule a.1 evaluate to `65023 / 256`, whereas the exact net byte savings is `253` (`256` raw bytes vs `3` encoded bytes `[A, 256, 1]`).
   - `Papers.arxiv_1501_05542.paperRuleA1_violates_overhead_bound` exhibits the concrete 1527-byte input $A^{256} B A^{256} (B A)^{507}$ (`ruleA1Counterexample`) on which both readings of Rule a.1 yield `254 / 256 > 0` for `'A'` (marking `'A'` compressible), inflating the encoded file size to `1560 > 1527 + 32` bytes and exceeding the 32-byte worst-case overhead bound.
   - **Sharp repair**: Replacing Rule a.1 with `exactLongRunCounter chunk s c` (summing $\ell - (2 + \lfloor (\ell - 1) / \mathrm{chunk} \rfloor)$ over runs of `c`) gives exact byte savings (`exactLongRunCounter_eq`), globally minimizes payload length over all $2^{256}$ bit-lists (`length_encodeBytePayload_optimal`), and unconditionally restores the 32-byte worst-case overhead bound (`length_encodeByteFile_le`) for both Section 2.5 (`chunk = 255`) and Section 3 (`chunk = 254`).

2. **Section 2.6 Bit-Level `long_run` Compressibility Inequality (`arXiv:1501.05542`)**: For bit-level `long_run` encoding with 7-bit run fields (values `1..127` terminating, `128` continuing), the preprint writes the compressibility threshold as $\mathrm{number\_of\_bits}(b) > \mathrm{number\_of\_runs}(b) \cdot 8 + \mathrm{long\_run}(b) \cdot (1/128)$. Each escape token `128` occupies $7$ bits rather than $1/128$ bit, so a compressible bit `b` uses $8 \cdot \mathrm{numRunsOf}(s, b) + 7 \cdot \mathrm{longRunEscapes}(127, s, b)$ encoded bits.
   - `Papers.arxiv_1501_05542.paperBitLongRun_violates_overhead_bound` exhibits the concrete 162-bit input $0^{128} (1 0)^{17}$ (`bitLongRunCounterexample`) where `false` has `145` bits, `18` runs, and `1` escape token: the literal formula checks `145 > 144 + 1/128` and marks `false` compressible, inflating the bitstream to `170 > 162 + 2` bits.
   - **Sharp repair**: Using `optimalBitBitList s b := decide (8 * numRunsOf s b + 7 * longRunEscapes 127 s b < s.count b)` reduces to the paper's exact short-run rule `8 * numRunsOf s b < s.count b` (Section 2.6) whenever all runs have length $\le 127$ (`optimalBitBitList_shortRuns`), minimizes payload length over all four bit-lists (`length_encodeBitPayload_optimal`), and unconditionally guarantees the 2-bit worst-case overhead bound (`length_encodeBitStream_le`).

3. **Minor Example & Implementation Notes**:
   - In Section 2.5, the decoding walkthrough for `[C][20]` writes `C 21 times`; the Section 2.5 codec rules decode `[C][20]` to 20 copies of `C` (`section2_5_longRun_examples`).
   - In Appendix A.2 Table 1, Standard RLE on `AAAAAAAAABBBBBBCDCDCDCDCDCDCDCD` is printed as `=33chars (ratio: 116.13%)`, whereas the actual count is `36` characters ($36 / 31 \approx 116.13\%$, matching Appendix A.1(1); verified in `appendix_benchmark_1`).
   - Section 3 notes the 0–255 implementation scheme with escape `255` (`254 + more`) and normal runs `1..254`; our parameterized byte codec (`encodeByteFile chunk`) instantiates both Section 2.5 (`chunk = 255`) and Section 3 (`chunk = 254`). Three flowchart figures in Section 3 are graphical; the formalized algorithms follow the accompanying Section 3 prose specifications and Section 3.4 file format.
