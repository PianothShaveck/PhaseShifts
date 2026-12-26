# Phase shifts of integer tetration in squarefree radices

**Manuscript** by [Marco Ripà](https://orcid.org/0000-0002-6036-5541) and [Aldo Roberto Pessolano](https://orcid.org/0009-0005-6539-2249), version 5, 26 December 2026. [Zenodo deposit, corrected files v5.1](https://doi.org/10.5281/zenodo.25669493).

**Lean formalization** by Aldo Roberto Pessolano ([@PianothShaveck](https://github.com/PianothShaveck)), responsible author and maintainer. He directed the work. AI agents wrote the Lean code and performed the comparisons and audits.

Two power towers of consecutive heights agree on a suffix. Find the first column where they differ and subtract the taller tower's digit from the shorter tower's digit modulo the radix. Which cycles can this shift trace, and where should one start reading them?

For example, the first five decimal shifts for base 4 are 8, 6, 2, 4, 8. The gains in the common suffix length start with 0, 1, 1, 1. Constant speed begins at height two. The ordered word is therefore **6248**. Starting at height one would give **8624**, a rotation that no admissible even base realizes at its first stable height.

## Reading the comparison

[Challenge.lean](Challenge.lean) is a self-contained statement module over pinned Mathlib imports. Its 124 theorem holes correspond one for one to [comparator.json](comparator.json). Its definitions have explicit bodies. The configuration therefore has no missing definitions to request through `definition_names`. The proof root [V5.lean](V5.lean) imports [Solution.lean](Solution.lean), which combines [Decimal](Decimal.lean), [Phase](Phase.lean) and their supporting modules. The proofs do not import Challenge. [Audit.lean](Audit.lean) prints types and axiom dependencies, including all 124 targets and the eight definitions in the PhaseV5 namespace.

Compared with the manuscript supplement, the separate V5 module now participates in the Lake build and is the final Comparator module. The first 103 targets retain their names and statements. The last 21 include (4), multiplier components, ordered tails, Table 1, the borrow example and the first-column spectrum. The statement module adds the corresponding definitions and decimal encodings. The audit adds 29 entries. The pins and proof arguments are unchanged. Documentation, source comments, metadata and the preflight workflow refer to this integrated release. The common-index alternative is outside the comparison.

## Conventions and scope

- **Sections 1–2.** Integer tower base $a>1$, radix $r>1$, $T_0=1$, $T_{b+1}=a^{T_b}$. For $b>0$, $S_b$ counts matching trailing digits with leading zeros allowed. The signed difference is $D_b=T_b-T_{b+1}$. Lean takes the positive gap and negates its normalized residue. At zero, speed uses $S_0=0$ while local valuations use the actual gap $a-1$. The anchor $h$ is the least positive height from which **all** speed increments are constant. The local slope and unit coefficient in (2) are `slope` and `coef`. For odd $a$ at 2 these are $v_2(a^2-1)-1$ and 1. The minimum in (3) is encoded by `Slowest`. In (4) every base, including each prime factor, uses its own anchor. The default value of `start` outside its domain is irrelevant by `dataAt`.
- **Sections 3–4.** For squarefree $r$ with $r$ not dividing $a$, common prime factors are allowed. The cycle starts at $h$ or $h+1$. Radix 15 and base 5 show the delay can be necessary. Radix 6 and base 2 show periodicity can already hold before $h$. Base 22 in radix 6 attains the limiting speed before stabilizing. Eventual block frequencies use overlapping windows of any positive length and allow a finite prefix. The spectrum is exhaustive in the squarefree case. Realization works for every radix greater than one, with arbitrarily large bases and both anchor and speed equal to two. The separate squarefree multiple case has divergent speed and eventual period one.
- **Sections 5–6.** The decimal domain excludes multiples of ten. An APS is the ordered least word on the whole tail from $h$. The first four shifts recover it and a later starting height rotates it. The exact sets have 21 words for odd bases and 14 for even bases. Two of the sixteen even-digit candidates, 2684 and 8624, cannot start at the anchor of an even base. Table 1 has 35 witnesses across the two parities. The fourth field of `Decimal.witnesses` is a partial ratio check inherited from the earlier table. Use `PhaseV5.ratios` with `table_v5` for all successive pairs including the return to the first digit. Here zero marks the undefined ratio for the word 5 only. A dash in the even column means no witness exists.
- **Section 7.** The two historical tests use ordinary absolute differences of actual decimal digits at the literal positions, as restated in the manuscript. Corollary 6 uses a single sign determined by the least period and preserves circular distance. The sign need not be algebraically unique. Column $k$ is read at the zero-based position $S_b+k-1$. The spectrum result concerns $k=1$. The questions for $k\ge 2$ remain open here. The alternative initial valuation and a one-row substitution are mathematical comparisons, without assertions about live OEIS entries.
- **Section 8.** For a squarefree radix, the polynomial theorem assumes an integral orbit with nonzero successive differences, convergence in the $p$-adic integers for every prime dividing the radix, and nonzero derivative at each limit. It derives the local slopes and units, the multiplier and the least eventual period, without a bound on the start relative to stabilization. The finite theorems count the 4,000 even bases, 785 forecast pairs and 270 radix–order pairs and prove the underlying arithmetic conclusions. They do not certify a run of the separate experimental scripts. No script output is a proof input.

## Attribution and provenance

**Scientific contributions** as stated in the manuscript, with references expanded. Marco Ripà initiated the study of phase shifts of integer tetration in 2011 and formulated the conjecture on the 21 decimal cycles and its restriction to 14 cycles for even tetration bases in 2024. Building on his earlier investigations, he developed the decimal argument with AI assistance, proposed the inclusion of the previously proved multiplicative inequality from Conjecture 3.1 of Ripà and Di Pietro, reformulated his 2020 conjecture in modular terms, and posed the open problem in Section 7 for arbitrary squarefree radices. Aldo Roberto Pessolano used AI tools to derive the results for squarefree radices, run numerical checks, formalize the proofs in Lean, and write and revise the paper. Both authors take full responsibility for the mathematical content of this work.

**Earlier mathematics.** See Ripà's [2024 preprint](https://arxiv.org/abs/2411.00015v1), its [published appendix](https://doi.org/10.7546/nntdm.2025.31.3.607-616), and the [2020 conjecture](https://doi.org/10.7546/nntdm.2020.26.3.245-260). The manuscript credits [NOELOO6, PR 137883](https://github.com/lefttosolve2/open-math-agents/pull/137883#issuecomment-7269227257) and [D. Singh](https://isitsolved.com/journal/2612.00961/proof-of-ripas-asymptotic-phase-shift-conjecture-for-integer), with [Singh's correction](https://isitsolved.com/journal/2612.00962/correction-our-notes-on-oeis-a330445-a192820-a139394-and), for the general inclusion in the 21 words. See also [julianibarz, PR 143031](https://github.com/lefttosolve2/open-math-agents/pull/143031) and [NOELOO6, PR 185704](https://github.com/lefttosolve2/open-math-agents/pull/185704), including `compressDigits_even_geom_mem`. The comparison here includes exact realization by parity, first occurrences and periodicity on the full tail. We make no independent priority claim.

**Equation (4).** This is the last line of (3.4) in Conjecture 3.1 of [Ripà and Di Pietro](https://doi.org/10.7546/nntdm.2026.32.3.477-496). Camdon Ogle communicated a previous proof using the same local valuation argument, together with a Lean 4.19.0 formalization, to Marco Ripà on 6 December 2026. He provided an unpublished manuscript on 8 December 2026. The Lean deduction here is independent and uses the local results of this project. It covers that inequality only. No material from Ogle's private development is distributed.

**Adapted code.** The [Left to Solve A376842 record](https://lefttosolve.com/p/oeis-a376842) and [PR 218026](https://github.com/lefttosolve2/open-math-agents/pull/218026) credit NOELOO6 for definitions and cdev9 (GitHub chimeric-potato) for local lemmas. See also [NOELOO6's earlier Lean source](https://github.com/NOELOO6/open-math-agents/blob/06a1ba2cdd93ee310b89f836a83a78b92a7d6b49/proofs/oeis-a376842.lean). [Decimal/Local.lean](Decimal/Local.lean) separates and abridges these declarations, removes the OMA dependency and uses a standalone namespace. [PhaseSupport.lean](PhaseSupport.lean) houses the tower recursions and a valuation interface based on Mathlib multiplicity. The compressed initial test is connected here to the least word of the entire tail.

**Production and review.** Under Pessolano's direction, AI agents developed the two branches, added Section 7, ported them together, and integrated the remaining v5 statements. The integration and checks used GPT-6.3 Astra in OpenAI Codex with T3 Code, Lean, Lake, Comparator, external kernels and local scripts. [formalization.yaml](formalization.yaml) records the source relationships and agent review. No independent human statement audit is claimed.

**Citation.** Marco Ripà and Aldo Roberto Pessolano. *Phase shifts of integer tetration in squarefree radices*. Manuscript, version 5, 26 December 2026. [doi:10.5281/zenodo.25669493](https://doi.org/10.5281/zenodo.25669493).

The code is licensed under [Apache-2.0](LICENSE). The upstream [NOTICE.txt](NOTICE.txt) is retained. The manuscript is excluded from this repository and its code licence.


## Reproduction

Use Linux with Git, Elan and a working Bubblewrap installation. Run these commands from this directory. The Mathlib cache command selects the imports used here.

```sh
lean --version
lake exe cache get Mathlib.NumberTheory.Padics.PadicVal.Basic Mathlib.NumberTheory.ArithmeticFunction.Carmichael Mathlib.FieldTheory.Finite.Basic Mathlib.Tactic.LinearCombination Mathlib.Tactic.Linarith Mathlib.Tactic.FieldSimp Mathlib.Tactic.Ring Mathlib.Tactic.Positivity Mathlib.Data.Nat.ChineseRemainder Mathlib.NumberTheory.Padics.RingHoms Mathlib.Analysis.SpecialFunctions.Log.Base Mathlib.Analysis.SpecificLimits.Basic Mathlib.Algebra.Polynomial.Derivative Mathlib.Tactic.FunProp Mathlib.Tactic.NormNum
lake build V5 Challenge Audit
lake comparator
```

Lean 4.36.0 is pinned together with Mathlib at commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Keep the committed manifest. The only expected proof-hole warnings come from Challenge. The permitted axioms are `propext`, `Quot.sound` and `Classical.choice`.

## Manuscript to Lean

Each name opens the exact statement, including its hypotheses and quantifiers. The adjacent link opens the proof. Numbers in parentheses refer to the displayed equations in the deposited manuscript. Supporting lemmas include some stronger forms and concrete specializations. The order follows the comparison configuration.


### Ordered decimal words

| Statement | Proof | Source | Mathematical content |
|---|---|---|---|
| [`Decimal.exact_suffix`](Challenge.lean#L78) | [Decimal.Semantics](Decimal/Semantics.lean#L9) | §1 | Congruence modulo a power of ten holds exactly up to the shared suffix length. |
| [`Decimal.signed_digit`](Challenge.lean#L80) | [Decimal.Semantics](Decimal/Semantics.lean#L22) | §1 | The shift is the shorter tower’s digit minus its successor’s digit modulo ten, in the first unmatched column. |
| [`Decimal.positive_speed`](Challenge.lean#L83) | [Decimal.Semantics](Decimal/Semantics.lean#L125) | §§1–2 | Every permanent decimal speed on the stated domain is positive. |
| [`Decimal.unique_word`](Challenge.lean#L84) | [Decimal.Odd](Decimal/Odd.lean#L253) | §6 | Each admissible base determines exactly one ordered word of least period. |
| [`Decimal.period_four`](Challenge.lean#L85) | [Decimal.Semantics](Decimal/Semantics.lean#L33) | §6 | Four is a period from the first stable height, even when the least period is shorter. |
| [`Decimal.excluded`](Challenge.lean#L87) | [Decimal.Even](Decimal/Even.lean#L185) | §5 | Even bases cannot start the rotations 2684 or 8624. |
| [`Decimal.decimal_exact`](Challenge.lean#L89) | [Decimal.Classification](Decimal/Classification.lean#L81) | §6, Theorem 5 | Exactly the 21 listed words occur in decimal. |
| [`Decimal.even_exact`](Challenge.lean#L90) | [Decimal.Progressions](Decimal/Progressions.lean#L63) | §6, Theorem 5 | Exactly the 14 listed words occur at even tower bases. |
| [`Decimal.odd_exact`](Challenge.lean#L91) | [Decimal.Semantics](Decimal/Semantics.lean#L70) | §6, Theorem 5 | All 21 words occur at odd tower bases. |
| [`Decimal.families`](Challenge.lean#L92) | [Decimal.Progressions](Decimal/Progressions.lean#L45) | §§5–6 | Each of the 14 words occurs along an infinite arithmetic progression of even bases. |
| [`Decimal.order_all`](Challenge.lean#L93) | [Decimal.Order](Decimal/Order.lean#L96) | §6, Table 1 | The unrestricted table lists each word at its least admissible base, in increasing order. |
| [`Decimal.order_even`](Challenge.lean#L94) | [Decimal.Order](Decimal/Order.lean#L99) | §6, Table 1 | The even-base table lists the least even witnesses in increasing order. |
| [`Decimal.order_odd`](Challenge.lean#L95) | [Decimal.Order](Decimal/Order.lean#L102) | §6, Table 1 | The odd-base table lists the least odd witnesses in increasing order. |

### Actual digits and conventions

| Statement | Proof | Source | Mathematical content |
|---|---|---|---|
| [`Decimal.Section7.circular_at`](Challenge.lean#L140) | [Decimal.TwoSteps](Decimal/TwoSteps.lean#L27) | §7 | Circular distance between the actual digits is the shorter distance from the shift to zero. |
| [`Decimal.Section7.circular_advanced`](Challenge.lean#L142) | [Decimal.TwoSteps](Decimal/TwoSteps.lean#L39) | §7 | After any number of steps at constant speed the advanced column gives that same distance formula. |
| [`Decimal.Section7.corollary6`](Challenge.lean#L144) | [Decimal.TwoSteps](Decimal/TwoSteps.lean#L98) | §7, Corollary 6 | A shift two heights later has the sign fixed by the least period. The circular distance is unchanged. |
| [`Decimal.Section7.table2_odd`](Challenge.lean#L151) | [Decimal.Historical](Decimal/Historical.lean#L46) | §7, Table 2 | Base 3 gives pairs (9,3) and (9,5). Their ordinary distances differ. |
| [`Decimal.Section7.table2_even`](Challenge.lean#L155) | [Decimal.Historical](Decimal/Historical.lean#L56) | §7, Table 2 | Base 4 gives pairs (2,8) and (3,7). Their ordinary distances differ. |
| [`Decimal.Section7.refute_odd`](Challenge.lean#L159) | [Decimal.Historical](Decimal/Historical.lean#L66) | §7 | The one-step absolute-distance assertion for odd bases is false as restated in the manuscript. |
| [`Decimal.Section7.refute_even`](Challenge.lean#L160) | [Decimal.Historical](Decimal/Historical.lean#L70) | §7 | The two-step absolute-distance assertion for even bases is false as restated in the manuscript. |
| [`Decimal.Section7.seven_shifts`](Challenge.lean#L161) | [Decimal.OneStep](Decimal/OneStep.lean#L19) | §7 | For base 7 the shifts at heights 7 and 8 are 6 and 8. Neither choice of sign works. |
| [`Decimal.Section7.no_signed_one_step`](Challenge.lean#L165) | [Decimal.OneStep](Decimal/OneStep.lean#L29) | §7 | Even an index-dependent sign cannot give the proposed one-step rule for all odd bases. |
| [`Decimal.Section7.twentyOne`](Challenge.lean#L168) | [Decimal.Convention](Decimal/Convention.lean#L16) | §7 | Base 21 starts at height two with 2486 when the initial shared length is zero. |
| [`Decimal.Section7.alternate_twentyOne`](Challenge.lean#L172) | [Decimal.Convention](Decimal/Convention.lean#L35) | §7 | Using the raw valuation at height zero starts base 21 at height one with 6248. |
| [`Decimal.Section7.order_with_replacement`](Challenge.lean#L176) | [Decimal.Convention](Decimal/Convention.lean#L77) | §7 | Replacing that word at 21 alone gives first bases 19 and 23 for 4862 and 2486. |

### Local arithmetic and period spectrum

| Statement | Proof | Source | Mathematical content |
|---|---|---|---|
| [`Phase.suffix`](Challenge.lean#L245) | [Phase.Results](Phase/Results.lean#L10) | §1 | For any radix above one the count exactly characterizes shared suffixes at positive heights. |
| [`Phase.digit_diff`](Challenge.lean#L247) | [Phase.Results](Phase/Results.lean#L15) | §1 | The signed shift is the difference of the two quotients modulo the radix in the first unmatched column. |
| [`Phase.signed_step`](Challenge.lean#L250) | [Phase.Results](Phase/Results.lean#L43) | §2, equation (2) | At a prime coprime to the base, the stride test determines the next valuation and signed unit. |
| [`Phase.odd_data`](Challenge.lean#L256) | [Phase.Results](Phase/Results.lean#L58) | §2 | For odd unit primes the multiplicative order gives the slope and coefficient. |
| [`Phase.binary_data`](Challenge.lean#L259) | [Phase.Results](Phase/Results.lean#L75) | §2 | For odd bases the binary slope comes from the square of the base and the unit coefficient is one. |
| [`Phase.squarefree_law`](Challenge.lean#L261) | [Phase.Results](Phase/Results.lean#L95) | §3, Theorem 2, equation (6) | For squarefree radix not dividing the base, one multiplier governs the shifts from the anchor. The exact eventual period divides the Carmichael value and begins by the next step. |
| [`Phase.drop_exact`](Challenge.lean#L269) | [Phase.Start](Phase/Start.lean#L37) | §3 | When a common prime attains the minimum at the anchor, periodicity starts exactly one step later. |
| [`Phase.first_product`](Challenge.lean#L272) | [Phase.First](Phase/First.lean#L92) | §4, equation (7) | At a positive height the limiting speed and a nonzero product of base and shift characterize being at or past the anchor. |
| [`Phase.sharp_anchor`](Challenge.lean#L275) | [Phase.First](Phase/First.lean#L130) | §4, following (7) | Adding a test at the preceding height characterizes the anchor itself. |
| [`Phase.spectrum`](Challenge.lean#L279) | [Phase.Start](Phase/Start.lean#L49) | §4, Theorem 3 | For squarefree radices the possible least periods outside the multiple case are exactly the divisors of the Carmichael value. |
| [`Phase.family_formula`](Challenge.lean#L281) | [Phase.Family](Phase/Family.lean#L29) | §4 | For base one plus a radix power times a coprime unit, the shared length and shift have explicit formulas. |
| [`Phase.realize`](Challenge.lean#L283) | [Phase.Family](Phase/Family.lean#L85) | §4, Theorem 3 | For any radix above one each divisor occurs for arbitrarily large bases with anchor two and speed two. |
| [`Phase.multiple`](Challenge.lean#L285) | [Phase.Multiple](Phase/Multiple.lean#L11) | §4 | If the squarefree radix divides the base, the count and nonzero shift have explicit formulas. |
| [`Phase.diverges`](Challenge.lean#L288) | [Phase.Multiple](Phase/Multiple.lean#L42) | §4 | In the multiple case the speed has a lower bound growing linearly with height. |
| [`Phase.constant_multiple`](Challenge.lean#L290) | [Phase.Multiple](Phase/Multiple.lean#L68) | §4 | In the multiple case the eventual shift period is one. |
| [`Phase.Sentinel.anchor`](Challenge.lean#L296) | [Phase.Sentinel](Phase/Sentinel.lean#L83) | §3 | In radix 15 base 5 has anchor one and speed one. |
| [`Phase.Sentinel.digits`](Challenge.lean#L297) | [Phase.Sentinel](Phase/Sentinel.lean#L111) | §3 | In radix 15 base 5 has shift two at height one and five thereafter. |
| [`Phase.FalseHit.example22`](Challenge.lean#L301) | [Phase.FalseHit](Phase/FalseHit.lean#L59) | §4 | Base 22 in radix 6 attains speed one early but first stabilizes at height three. |

### Radix ten, lifting and prediction

| Statement | Proof | Source | Mathematical content |
|---|---|---|---|
| [`Phase.decimal_tower`](Challenge.lean#L353) | [Phase.Link](Phase/Link.lean#L11) | §1 | Both tower recursions agree at every height. |
| [`Phase.decimal_count`](Challenge.lean#L354) | [Phase.Link](Phase/Link.lean#L16) | §1 | Both suffix counts agree, including at height zero. |
| [`Phase.decimal_digit`](Challenge.lean#L355) | [Phase.Link](Phase/Link.lean#L24) | §1 | Both signed shifts agree at every positive height. |
| [`Phase.decimal_stable`](Challenge.lean#L357) | [Phase.Link](Phase/Link.lean#L35) | §1 | The additive convention agrees with constant integer speed. |
| [`Phase.decimal_anchor`](Challenge.lean#L359) | [Phase.Link](Phase/Link.lean#L50) | §1 | The two definitions select the same first stable height and speed. |
| [`Phase.decimal_period`](Challenge.lean#L361) | [Phase.Link](Phase/Link.lean#L62) | §1 | Periods of the ordered tail agree under reduction modulo ten. |
| [`Phase.decimal_cycle`](Challenge.lean#L363) | [Phase.Link](Phase/Link.lean#L80) | §1 | The decimal word length is also the least eventual period. |
| [`Phase.local_digit`](Challenge.lean#L371) | [Phase.CRT](Phase/CRT.lean#L47) | §2 | Formula (1) gives the projection onto each prime component. |
| [`Phase.stabilizes`](Challenge.lean#L380) | [Phase.Converge](Phase/Converge.lean#L44) | §2 | The tower residues stabilize modulo every positive integer. |
| [`Phase.shared`](Challenge.lean#L382) | [Phase.Converge](Phase/Converge.lean#L72) | §2 | For a prime dividing the base the gap has explicit valuation and leading unit, with the opposite sign to the shift. |
| [`Phase.lifting`](Challenge.lean#L390) | [Phase.Forecast](Phase/Forecast.lean#L10) | §2 | Lemma 1 gives the valuation and leading unit after exponentiation. |
| [`Phase.forecast`](Challenge.lean#L394) | [Phase.Forecast](Phase/Forecast.lean#L54) | §2, equation (5) | Formula (5) predicts every later residue and the permanent replacement digit. |
| [`Phase.local_growth`](Challenge.lean#L399) | [Phase.Forecast](Phase/Forecast.lean#L82) | §2 | Every local valuation grows strictly from the first stable height. |
| [`Phase.Head.exactData`](Challenge.lean#L414) | [Phase.Heads](Phase/Heads.lean#L66) | §2 | A p-adic leading pair determines nonvanishing and the valuation. |
| [`Phase.tower_limit`](Challenge.lean#L423) | [Phase.Limit](Phase/Limit.lean#L10) | §2 | The tower converges in every ring of p-adic integers. |
| [`Phase.leading_error`](Challenge.lean#L425) | [Phase.Limit](Phase/Limit.lean#L29) | §2 | The error relative to that limit has the valuation and signed leading unit of the current difference. |

### Examples and cycle statistics

| Statement | Proof | Source | Mathematical content |
|---|---|---|---|
| [`Phase.Sentinel.sentinel_data`](Challenge.lean#L308) | [Phase.Sentinel](Phase/Sentinel.lean#L121) | §3 | Radix 15 and base 5 give a one-step delay, with explicit coefficients. |
| [`Phase.FalseHit.false_data`](Challenge.lean#L435) | [Phase.FalseHit](Phase/FalseHit.lean#L86) | §4 | Base 22 in radix 6 gives the stated valuations, counts, speeds and initial shift. |
| [`Phase.FalseHit.two_six`](Challenge.lean#L440) | [Phase.FalseHit](Phase/FalseHit.lean#L99) | §3 | Radix 6 and base 2 give a constant digit before permanent speed. |
| [`Phase.lambda_sf`](Challenge.lean#L450) | [Phase.Period](Phase/Period.lean#L51) | §4 | The squarefree Carmichael exponent is the least common multiple of the prime predecessors. |
| [`Phase.necessary`](Challenge.lean#L452) | [Phase.Period](Phase/Period.lean#L72) | §3 | Even a single repeated shift after stabilization forces divisibility by the cycle length. |
| [`Phase.cycle_from`](Challenge.lean#L478) | [Phase.Frequency](Phase/Frequency.lean#L76) | §3 | Each phase on the cycle has a distinct first digit. |
| [`Phase.block_card`](Challenge.lean#L481) | [Phase.Frequency](Phase/Frequency.lean#L101) | §3 | Every positive length has exactly L blocks on the cycle. |
| [`Phase.block_support`](Challenge.lean#L483) | [Phase.Frequency](Phase/Frequency.lean#L105) | §3 | The finite support is exactly the set of blocks on the periodic tail. |
| [`Phase.block_frequency`](Challenge.lean#L485) | [Phase.Frequency](Phase/Frequency.lean#L124) | §3 | Overlapping block frequencies converge to uniform mass on the support from any starting index. |
| [`Phase.block_entropy`](Challenge.lean#L488) | [Phase.Frequency](Phase/Frequency.lean#L168) | §3 | For every positive block length the limiting distribution has Shannon entropy log₂ L bits. |
| [`Phase.entropy_rate`](Challenge.lean#L490) | [Phase.Frequency](Phase/Frequency.lean#L177) | §3 | Entropy per symbol tends to zero. |
| [`Phase.family_anchor`](Challenge.lean#L499) | [Phase.Family](Phase/Family.lean#L47) | §4 | The prescribed family has first stable height two and speed t. |
| [`Phase.family_least`](Challenge.lean#L500) | [Phase.Family](Phase/Family.lean#L71) | §4 | Its least eventual period is the multiplicative order of the parameter. |

### Witnesses and parity

| Statement | Proof | Source | Mathematical content |
|---|---|---|---|
| [`Decimal.five_counts`](Challenge.lean#L507) | [Phase.Examples](Phase/Examples.lean#L11) | §6 | Decimal base 5 gives the five suffix counts and first stable height four. |
| [`Decimal.sample_values`](Challenge.lean#L510) | [Phase.Examples](Phase/Examples.lean#L41) | §6 | Bases 7 and 77 have the two asserted local valuation sequences. |
| [`Decimal.threeHundredOne`](Challenge.lean#L513) | [Phase.Examples](Phase/Examples.lean#L82) | §1 | Base 301 has different first words under the two height-zero conventions. |
| [`Decimal.four_cycle`](Challenge.lean#L518) | [Phase.Examples](Phase/Examples.lean#L105) | §1 | Base 4 has the stated first mismatch and different rotations from heights one and two. |
| [`Phase.permanent_four`](Challenge.lean#L525) | [Phase.Examples](Phase/Examples.lean#L115) | §2 | All decimal towers of base 4 from height three end in 96. |
| [`Phase.permanent_fifteen`](Challenge.lean#L527) | [Phase.Examples](Phase/Examples.lean#L124) | §2 | From height two the radix-15 residue is 200 modulo 225. |
| [`Decimal.table_one`](Challenge.lean#L571) | [Phase.Table](Phase/Table.lean#L112) | §6 | Both word sets and all 35 parity minima and starting heights are checked. This older statement tests only the nonzero stored ratios. See PhaseV5.table_v5 for full coverage. |
| [`Decimal.order_five`](Challenge.lean#L584) | [Phase.Parameters](Phase/Parameters.lean#L9) | §5 | The explicit exponent equals multiplicative order modulo five. |
| [`Decimal.even_parameters`](Challenge.lean#L585) | [Phase.Parameters](Phase/Parameters.lean#L20) | §5 | The multiplier, initial quotient, slope and order-four obstruction hold for every admissible even base. |
| [`Decimal.two_origins`](Challenge.lean#L594) | [Phase.Parameters](Phase/Parameters.lean#L69) | §5 | Bases 4 and 72 share a multiplier and start in distinct phases. |
| [`Decimal.even_class`](Challenge.lean#L605) | [Phase.Classes](Phase/Classes.lean#L8) | §5 | The prescribed residue class preserves parity, anchor, speed and word. |
| [`Decimal.starting_cases`](Challenge.lean#L610) | [Phase.Classes](Phase/Classes.lean#L43) | §5 | The two cases give the starting height and local valuations. |
| [`Decimal.balanced_word`](Challenge.lean#L624) | [Phase.Tie](Phase/Tie.lean#L11) | §6 | The four unit classes of the balanced family give their stated words. |
| [`Decimal.tied_decimal`](Challenge.lean#L626) | [Phase.Tie](Phase/Tie.lean#L26) | §6 | A tie at a stable height forces equal slopes, the balanced base and its exact word. |
| [`Phase.family_congruence`](Challenge.lean#L634) | [Phase.Details](Phase/Details.lean#L8) | §4 | The power congruence holds for every exponent divisible by the prescribed radix power. |
| [`Decimal.odd_five`](Challenge.lean#L640) | [Phase.Details](Phase/Details.lean#L23) | §6 | For odd multiples of five the first stable height is at least two and only the prime 2 attains the minimum there and thereafter. |
| [`Decimal.sixteen`](Challenge.lean#L647) | [Phase.EndFacts](Phase/EndFacts.lean#L10) | §5 | The sixteen candidates are exactly the nonzero pairs. The even list omits precisely the order-four cycles with predecessor four. |
| [`Decimal.odd_bound`](Challenge.lean#L654) | [Phase.EndFacts](Phase/EndFacts.lean#L19) | §6 | For odd a at least five the binary slope satisfies both exponential bounds. |
| [`Decimal.odd_shared_increment`](Challenge.lean#L656) | [Phase.EndFacts](Phase/EndFacts.lean#L48) | §6 | For odd multiples of five the local gain at five from height two exceeds the binary slope. |

### Finite domains and polynomial orbits

| Statement | Proof | Source | Mathematical content |
|---|---|---|---|
| [`Phase.even_size`](Challenge.lean#L672) | [Phase.Counts](Phase/Counts.lean#L35) | §8 | The even-base test domain has 4000 elements. |
| [`Phase.forecast_size`](Challenge.lean#L673) | [Phase.Counts](Phase/Counts.lean#L36) | §8 | The prediction test domain has 785 pairs. |
| [`Phase.order_size`](Challenge.lean#L674) | [Phase.Counts](Phase/Counts.lean#L38) | §8 | The sum of the numbers of admissible orders is 270. |
| [`Phase.finite_even`](Challenge.lean#L676) | [Phase.Counts](Phase/Counts.lean#L47) | §8 | Every base in the even sample obeys the formula for the anchor and word. |
| [`Phase.finite_forecast`](Challenge.lean#L679) | [Phase.Counts](Phase/Counts.lean#L56) | §8 | Every prediction sample satisfies the congruence at the three requested heights. |
| [`Phase.construction_orders`](Challenge.lean#L683) | [Phase.Counts](Phase/Counts.lean#L67) | §8 | A single unit realizes each given order at every t at least two, including two and three. |
| [`Phase.secant_polynomial`](Challenge.lean#L701) | [Phase.Secant](Phase/Secant.lean#L35) | §8 | A bivariate integral polynomial gives the difference quotient and specializes to the derivative. |
| [`Phase.ratio_limit`](Challenge.lean#L708) | [Phase.Secant](Phase/Secant.lean#L76) | §8 | The exact integral ratios converge to the derivative. |
| [`Phase.polynomial_local`](Challenge.lean#L720) | [Phase.LocalPoly](Phase/LocalPoly.lean#L36) | §8 | Eventually the ratios have the derivative's leading data and strictly positive valuation. |
| [`Phase.poly_lines`](Challenge.lean#L753) | [Phase.Lines](Phase/Lines.lean#L79) | §8 | All prime valuations become affine and their minimum has a fixed active set. |
| [`Phase.period_criterion`](Challenge.lean#L768) | [Phase.Polynomial](Phase/Polynomial.lean#L45) | §8 | Given the eventual affine and unit data and nonzero errors, the periods are exactly the multiples of the lcm of the active orders. |
| [`Phase.polynomial_law`](Challenge.lean#L771) | [Phase.Polynomial](Phase/Polynomial.lean#L74) | §8 | Under the original orbit hypotheses the shifts obey the CRT multiplier law and the least eventual period divides the Carmichael exponent. |

### Integrated results from V5

| Statement | Proof | Source | Mathematical content |
|---|---|---|---|
| [`PhaseV5.dataAt`](Challenge.lean#L798) | [V5](V5.lean#L16) | §2 (3) | For a squarefree radix not dividing the base, start selects the first stable height and the speed is the minimum slope. |
| [`PhaseV5.common_power`](Challenge.lean#L803) | [V5](V5.lean#L30) | §2 (4) | For a prime avoiding the base, the common exponent gives the slope plus one at 2 and the slope itself elsewhere. |
| [`PhaseV5.test_power`](Challenge.lean#L805) | [V5](V5.lean#L59) | §2 (4) | For the same primes a slope lower bound is equivalent to the corresponding prime-power congruence. |
| [`PhaseV5.product_power`](Challenge.lean#L807) | [V5](V5.lean#L68) | §2 (4) | A fixed power congruence to one on all prime factors passes to the positive integer itself. |
| [`PhaseV5.multiplicative_bound`](Challenge.lean#L809) | [V5](V5.lean#L85) | §2 (4) | For composite squarefree r not dividing a, the final speed of a is at least the minimum final speed of its prime factors. Each base uses its own start. |
| [`PhaseV5.components`](Challenge.lean#L818) | [V5](V5.lean#L117) | §3 (6) | For each prime of a squarefree radix the multiplier component is nonzero exactly when that prime is active. |
| [`PhaseV5.multiplier_nonzero`](Challenge.lean#L820) | [V5](V5.lean#L125) | §3 (6) | At the anchor for a squarefree radix not dividing the base, the multiplier is nonzero. |
| [`PhaseV5.four_iff`](Challenge.lean#L827) | [V5](V5.lean#L136) | §1, §6 | At the first stable decimal height, packing four shifts gives a word exactly when it is the ordered APS of the entire tail. |
| [`PhaseV5.code_iff`](Challenge.lean#L829) | [V5](V5.lean#L143) | §1, §6 | For candidates among the 21 words, the numerical four-shift encoding is equivalent to the full APS predicate. |
| [`PhaseV5.ratio_rows`](Challenge.lean#L839) | [V5](V5.lean#L159) | §6, Table 1 | The ratio list covers the 21 words exactly once. Every cyclic pair has the listed ratio modulo five, except that division is undefined for the word 5. |
| [`PhaseV5.tail_ratios`](Challenge.lean#L845) | [V5](V5.lean#L167) | §6, Table 1 | For any realized row the ratio rule, including the zero-denominator case, holds at every offset. |
| [`PhaseV5.column_one`](Challenge.lean#L855) | [V5](V5.lean#L186) | §7 | At positive heights the first column beyond the common suffix equals the shift for any radix above one. |
| [`PhaseV5.borrow`](Challenge.lean#L857) | [V5](V5.lean#L190) | §7 | For base 3 in decimal at height 2 the hundreds digits give residue 1. The normalized difference ends in 04. Column 14 gives zero. |
| [`PhaseV5.col_iff`](Challenge.lean#L869) | [V5](V5.lean#L208) | §7 | From any positive cutoff the eventual periods of column one coincide with those of the phase sequence. |
| [`PhaseV5.col_min_iff`](Challenge.lean#L871) | [V5](V5.lean#L220) | §7 | The least positive eventual periods agree under the same conditions. |
| [`PhaseV5.col_spectrum`](Challenge.lean#L876) | [V5](V5.lean#L227) | §7 | In squarefree radices, with multiples excluded, column one realizes exactly the divisors of the Carmichael value. |
| [`PhaseV5.col_extrema`](Challenge.lean#L878) | [V5](V5.lean#L240) | §7 | The minimum and maximum of this spectrum are one and the Carmichael value. |
| [`PhaseV5.col_all`](Challenge.lean#L881) | [V5](V5.lean#L251) | §7 | Every admissible tower base in a squarefree radix has a least eventual period for column one. |
| [`PhaseV5.table_v5`](Challenge.lean#L885) | [V5](V5.lean#L256) | §6, Table 1 | All 35 witnesses have the asserted parity minima and first stable heights, and satisfy the complete cyclic ratio rule at every offset. |
| [`PhaseV5.every_offset`](Challenge.lean#L892) | [V5](V5.lean#L270) | §1, §6 | Starting later reads the corresponding rotation of the original ordered word. Its length stays minimal at every offset. |
| [`PhaseV5.even_components`](Challenge.lean#L897) | [V5](V5.lean#L283) | §5, Proposition 4 | For an admissible even base with its exact order-power factorization, only 5 is active. Its multiplier equals both the explicit formula and the ratio of the first two shifts. |
