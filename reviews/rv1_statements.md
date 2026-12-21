# rv1: statements and modules M06, M07, M08, M11, M12

Reviewed at `e625f7b` against the printed paper (all 15 pages). Full build passes. Lemmas quoted as `Rv1.x` were proved in a scratch module
(source in the appendix); each depends only on `propext, Classical.choice, Quot.sound`, except `Rv1.blaschke_iff` (see F4).

## Verdicts
| Item | Verdict |
|---|---|
| `Defs.lean` | faithful; freeze |
| `exists_isSlicing`, `IsSlicing.ae_eq`, `theorem21`, `necessity`, `sufficiency`, `theorem24` | faithful |
| `proposition22`, `corollary23`, `lemma26`, `lemma27`, `lemma28`, `p109_inequality` | faithful; restrictions F1-F3 to be disclosed |
| M06, M07, M08, M11 | accept |
| M12 | accept; stale document and one import (F6) |

**No blocker. No major finding.** Still `sorry`: `theorem21`, `sufficiency`, `theorem24` (`Statements.lean`), hence `corollary23` uses `sorryAx`.
Every other main statement above has only the three standard axioms (checked with `#print axioms`). For the three open ones this review
covers the statement, not a proof.

## Answers to the questions

**1. `ClosedPositiveCurrent`.** It is the usual notion.
* *Positivity.* `i∑θ_jk dz_j∧dz̄_k ≥ 0` iff `∑θ_jk ξ_j ξ̄_k ≥ 0` for all `ξ`. The transposed form `∑ ξ̄_j ξ_k θ_jk` gives the same condition, as `ξ` runs
  over all of `ℂ²` (`Rv1.transposed`). `0 ≤` in `ℂ` includes "imaginary part 0", as it should. For `θ_jk = ∂_j∂̄_k u` it is the Levi form.
* *Closedness.* `∂Θ = 0` iff `∂_lθ_jk = ∂_jθ_lk`; `∂̄Θ = 0` iff `∂̄_lθ_jk = ∂̄_kθ_jl`. The indices agree; the sign `-1` of the distributional derivative is on both sides.
* *Continuity* is rightly omitted: `exists_density` proves that the coefficients are measures.
* *Redundancy.* `closed_dzbar` follows from `nonneg` and `closed_dz` (`Rv1.closed_dzbar_of`). Keep it: it is the definition of `dΘ = 0`.
* *Non-vacuous.* `i dz₁∧dz̄₁` is an instance (`Rv1.stdCurrent`), `|z₁|²` solves its equation (`Rv1.isSolution_std`), and its slices are
  `κ₁ w = dm|_D` for all `w`, `κ₂ = 0` (`Rv1.isSlicing_std`), so (1) is `|D_{z₁}|` (`Rv1.sliceMass_std`). `logCurrent` gives the singular examples.

**2. `IsSolution`.** Two derivatives, so no sign; order `∂_j∂̄_k` irrelevant (they commute). `u ∈ L¹_loc` makes the integral converge absolutely. In
`theorem21`, `theorem24` it is no extra demand, since `Lᵖ(D²) ⊆ L¹_loc`, `p ≥ 1`. `u` is real; nothing is lost, as `Θ` is real: if a complex `u` solves
the equation, so does `Re u`. `u` is not required to be plurisubharmonic, as in the paper.

**3. `IsSlicing`.** No junk value of the Bochner integral can occur: the inner integral converges for every `w` (`Rv1.inner_integrable`), the outer one on `D`
(`Rv1.outer_integrable`). The three conditions of `IsSliceKernel` are what this uses. The slices are unique only a.e., and all main statements are insensitive to that.
Conditions "for all `w`" cost nothing: `κ_w = 0` on a null set.

**4. `pdisc`, `sliceMass`.** `pdisc` is the set of p. 104, with `ζ̄z`. The denominator is not 0 for `ζ, z ∈ D`; only `z ∈ D` is used. `sliceMass` is (1), arguments in the right order; it is
measurable, so `eLpNorm` (which is `∞` for functions that are not a.e. strongly measurable) has no junk value.

**5. `zeroCount`, `crossCount`, `SameZeros`.** `ord_a` is that of the slice, with value `⊤ ↦ ∞` if the slice vanishes identically; that is a null set of `z`. The slices are analytic on `D`, so the value 0 of
`analyticOrderAt` for non-analytic functions does not occur. `ζ²` has count 2 (`Rv1.zeroCount_sq`). The centre of the cross is counted twice, as in (1); this matters only for `z ∈ V`, a null set. `crossCount` is a.e. equal to a
measurable function (`sliceMass_ae_eq`), so the upper integral `∫⁻` is the integral. `SameZeros f h` is equality of divisors. `Real.log 0 = 0` is on a null set.
The constant `π/2` is right: `∂∂̄ log|ζ| = ¼·2πδ`.

**6. Quantifiers.** `necessity`, `sufficiency`: `C` depends only on `p`, `ε`, not on `Θ, κ, u`. This is the meaning of `≲` on pp. 110, 116. `C ≤ 0` would only make
the statement stronger. The norm of the sum in place of the sum of norms is equivalent.

**7. Hypotheses.** None can be dropped in substance.
* `corollary23`, `h0`: for `h = 0` the left side holds (`f = 0`, `log 0 = 0`), and `n_V = ∞` (`Rv1.crossCount_zero`).
* `lemma28`, `1 < p`: false for `p = 1` (N-22; I checked the counterexample by hand). `μ` is arbitrary: σ-finiteness on `D²` is derived.
* `p109_inequality`, `ζ ≠ z`: with `log 0 = 0` it fails at `ζ = z`; in the paper the left side is `-∞` there.
* `lemma26`, `SFinite μ`: needed for Tonelli; the paper's "measure space" means this.
* `sufficiency`, finiteness of (1): without it the statement would also assert that every `Θ` has a solution, which the paper does not claim.

**8. Junk logarithm in `lemma28`.** At `ζ₂ = z₂` the Lean kernel is finite and the true one is `+∞`. Harmless: `μ{ζ₂ = z₂} = 0` for a.e. `z` when `μ` is σ-finite (`Rv1.diag_null`). To be said in the docstring (F2).

## Findings (all minor)

**F1. Coverage of the numbered results.** Missing: Theorem 2.5 (Andersson) and the Remark on `Dⁿ`, `n > 2`; both are declared (README §1, D-12). Theorem 2.5 cannot be stated as printed according to N-02, N-03 (not rechecked
here). Everything else with a number is present. *Fix*: none beyond keeping D-12 visible in the final README.

**F2. `lemma28`, docstring.** *Fix*: "**Lemma 2.8**, for `1 < p` (it is false for `p = 1`). In Lean the logarithm is `0`, not `+∞`, at `ζ₂ = z₂`; this changes the inner integral only for a null set of `z`."

**F3. Conclusions narrower in form than the paper.**
* `lemma26` bounds `T` on nonnegative `f`. "`T` is bounded in `Lᵖ` with norm ≤ `C`" follows from `|Tf| ≤ T|f|`. Mention it in the docstring, which is now only "Lemma 2.6 (Schur)"; also that the second hypothesis has `dμ(x)`, correcting the print (N-14).
* `proposition22` is for `κ z₂ (D_{z₁})`. The case of `θ₂₂` is the same statement after exchanging variables; one sentence suffices.
* `corollary23` starts from a function `h`, not from a variety `V`; the existence of `h` (Cousin II on `D²`) is not formalized (D-10). The docstring is only "Corollary 2.3."; *fix*: say this there, and that `V` carries multiplicities.

**F4. Optional addition.** The paper states (p. 105, after Theorem 2.4) that the Blaschke condition is equivalent to (1) for `p = 1`. It is not a declaration of the project, but follows in five lines from `theorem21` and `theorem24`
(`Rv1.blaschke_iff`, which inherits their `sorryAx`). Worth adding to M10.

**F5. `crossCount`, docstring.** Add: "the centre `z` is counted in both arms, as in (1); this affects only `z ∈ V`". `Defs.lean` is frozen, so do it only if the file is reopened.

**F6. `blueprint/M12_ZeroVarieties.md` is stale.** The status line says that `corollary23` depends on `sorryAx` through `theorem21` **and** `exists_isSlicing`, "now imported from `Statements.lean`". `exists_isSlicing` is proved and imported from
`Slices.lean`; only `theorem21` is open. *Fix*: status "depends on `sorryAx` only through `theorem21` (M10)"; in Requests drop `exists_isSlicing`. When M10 is merged, replace `public import ZeroSetsBidisk.Statements` in `ZeroVarieties.lean`.

**F7. `blueprint/README.md` differs from the code.** §2 "Slices" describes the Newtonian potential and an `L³` bound (M07 uses the Cauchy transform and `∂̄₂θ₁₁ = ∂̄₁θ₁₂`); §2 "Zeros" describes `½log(|h|²+δ)` (M11 uses the formula on complex lines). The module documents are right.
Table of §3: M11 does not depend on M07. *Fix*: update these three places.

**F8. Duplicates between M11 and M06.** `testSwap`/`swapTest`, `fderiv_swap`/`fderiv_comp_swap_apply`, `testDz_apply`/`testDz_eval`, `isOpen_unitDisc`/`isOpen_disc`, `tensorTest`/`prodTest`. M11 announces part of this. Merge at integration, or leave.

## Module documents
M06, M07, M08, M11, M12: every project declaration named exists (script), and so do the Mathlib and Tau Ceti lemmas I looked up; the displayed statements, the constants (`16 sup|∂∂̄S|`, `r₀`, `r`, `discK n`, `4M/ρ`) and the described
arguments match the code, except F6. The NOTEBOOK candidates of these modules (N-08, N-09, N-10, and N-12 to N-20 for §2.2) agree with the print on pp. 104-105 and 108-110; I did not redo the numerical checks quoted there.

## Appendix: scratch module
Compiles as `ZeroSetsBidisk/ScratchRv1.lean` (not committed as Lean code).
```lean
module
public import ZeroSetsBidisk
open MeasureTheory Metric Set ProbabilityTheory Filter
open scoped ENNReal Topology ComplexConjugate ComplexOrder Distributions
public noncomputable section
namespace ZB.Rv1

/-- The transposed positivity convention is the same condition. -/
theorem transposed (a : Fin 2 → Fin 2 → ℂ) :
    (∀ ξ : Fin 2 → ℂ, 0 ≤ ∑ j, ∑ k, ξ j * conj (ξ k) * a j k) ↔
      ∀ ξ : Fin 2 → ℂ, 0 ≤ ∑ j, ∑ k, conj (ξ j) * ξ k * a j k := by
  constructor <;> intro h ξ <;> simpa using h fun j ↦ conj (ξ j)

/-- `∂̄Θ = 0` follows from positivity and `∂Θ = 0`. -/
theorem herm {θ : Fin 2 → Fin 2 → 𝓓(bidisc, ℂ) →ₗ[ℂ] ℂ}
    (nonneg : ∀ φ : 𝓓(bidisc, ℂ), (∀ z, 0 ≤ φ z) → ∀ ξ : Fin 2 → ℂ,
      0 ≤ ∑ j, ∑ k, ξ j * conj (ξ k) * θ j k φ) (φ : 𝓓(bidisc, ℝ)) (j k : Fin 2) :
    θ j k (ofRealTest φ) = conj (θ k j (ofRealTest φ)) := by
  have h (ξ : Fin 2 → ℂ) :
      (∑ j, ∑ k, ξ j * conj (ξ k) * θ j k (ofRealTest φ)).im = 0 := by
    have := im_apply_ofRealTest (∑ j, ∑ k, (ξ j * conj (ξ k)) • θ j k)
      (fun ψ hψ ↦ by simpa [Fin.sum_univ_two] using nonneg ψ hψ ξ) φ
    simpa [Fin.sum_univ_two] using this
  have h1 := h ![1, 0]
  have h2 := h ![0, 1]
  have h3 := h ![1, 1]
  have h4 := h ![1, Complex.I]
  simp [Fin.sum_univ_two] at h1 h2 h3 h4
  fin_cases j <;> fin_cases k <;> apply Complex.ext <;> simp <;> linarith

/-- Hermitian symmetry on complex test functions. -/
theorem herm' {θ : Fin 2 → Fin 2 → 𝓓(bidisc, ℂ) →ₗ[ℂ] ℂ}
    (nonneg : ∀ φ : 𝓓(bidisc, ℂ), (∀ z, 0 ≤ φ z) → ∀ ξ : Fin 2 → ℂ,
      0 ≤ ∑ j, ∑ k, ξ j * conj (ξ k) * θ j k φ) (φ ψ : 𝓓(bidisc, ℂ))
    (h : ∀ z, ψ z = conj (φ z)) (j k : Fin 2) : θ j k ψ = conj (θ k j φ) := by
  obtain ⟨a, ha⟩ := exists_testFunction_coe_eq (Ω := bidisc) (f := fun z ↦ (φ z).re)
    (Complex.reCLM.contDiff.comp φ.contDiff).contDiffOn φ.hasCompactSupport.isCompact
    φ.tsupport_subset fun z hz ↦ by simp [image_eq_zero_of_notMem_tsupport hz]
  obtain ⟨b, hb⟩ := exists_testFunction_coe_eq (Ω := bidisc) (f := fun z ↦ (φ z).im)
    (Complex.imCLM.contDiff.comp φ.contDiff).contDiffOn φ.hasCompactSupport.isCompact
    φ.tsupport_subset fun z hz ↦ by simp [image_eq_zero_of_notMem_tsupport hz]
  have e1 : φ = ofRealTest a + Complex.I • ofRealTest b := by
    ext z
    simp only [TestFunction.coe_add, TestFunction.coe_smul, Pi.add_apply, Pi.smul_apply,
      ofRealTest_apply, smul_eq_mul, ha, hb]
    rw [mul_comm]; exact (Complex.re_add_im _).symm
  have e2 : ψ = ofRealTest a - Complex.I • ofRealTest b := by
    ext z
    rw [h z]
    simp only [TestFunction.coe_sub, TestFunction.coe_smul, Pi.sub_apply, Pi.smul_apply,
      ofRealTest_apply, smul_eq_mul, ha, hb]
    apply Complex.ext <;> simp
  rw [e2, e1, map_sub, map_smul, map_add, map_smul, herm nonneg a j k, herm nonneg b j k]
  simp [sub_eq_add_neg]

/-- The field `closed_dzbar` follows from `nonneg` and `closed_dz`. -/
theorem closed_dzbar_of {θ : Fin 2 → Fin 2 → 𝓓(bidisc, ℂ) →ₗ[ℂ] ℂ}
    (nonneg : ∀ φ : 𝓓(bidisc, ℂ), (∀ z, 0 ≤ φ z) → ∀ ξ : Fin 2 → ℂ,
      0 ≤ ∑ j, ∑ k, ξ j * conj (ξ k) * θ j k φ)
    (closed : ∀ (j k l : Fin 2) (φ : 𝓓(bidisc, ℂ)), θ j k (testDz l φ) = θ l k (testDz j φ))
    (j k l : Fin 2) (φ : 𝓓(bidisc, ℂ)) : θ j k (testDzbar l φ) = θ j l (testDzbar k φ) := by
  obtain ⟨ψ, hψ⟩ := exists_testFunction_coe_eq (Ω := bidisc) (f := fun z ↦ conj (φ z))
    (Complex.conjCLE.contDiff.comp φ.contDiff).contDiffOn φ.hasCompactSupport.isCompact
    φ.tsupport_subset fun z hz ↦ by simp [image_eq_zero_of_notMem_tsupport hz]
  have e (l) : ∀ z, testDzbar l φ z = conj (testDz l ψ z) := fun z ↦ by
    rw [testDz_eval, testDzbar_eval, hψ, dz_conj_comp, Complex.conj_conj]
  rw [herm' nonneg _ _ (e l), herm' nonneg _ _ (e k), closed]

/-- In `IsSlicing` the inner integral converges absolutely, for every `w`. -/
theorem inner_integrable {κ : Kernel ℂ ℂ} (h : IsSliceKernel κ) (φ : 𝓓(bidisc, ℂ)) (w : ℂ) :
    Integrable (fun ζ ↦ φ (ζ, w)) (κ w) := by
  obtain ⟨M, hM⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  obtain ⟨n, hn⟩ := exists_subset_discK_prod φ.hasCompactSupport.isCompact φ.tsupport_subset
  refine (integrableOn_iff_integrable_of_support_subset (s := discK n) fun ζ hζ ↦ ?_).1 ?_
  · exact (hn (subset_tsupport _ hζ)).1
  · exact IntegrableOn.of_bound (h.lt_top w _ (discK_subset n) (isCompact_discK n))
      (φ.continuous.comp (by fun_prop)).aestronglyMeasurable M (ae_of_all _ fun ζ ↦ hM _)

/-- In `IsSlicing` the outer integral converges absolutely. -/
theorem outer_integrable {κ : Kernel ℂ ℂ} (h : IsSliceKernel κ) (φ : 𝓓(bidisc, ℂ)) :
    IntegrableOn (fun w ↦ ∫ ζ, φ (ζ, w) ∂(κ w)) disc := by
  have := h.isSFiniteKernel
  obtain ⟨M, hM⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  obtain ⟨n, hn⟩ := exists_subset_discK_prod φ.hasCompactSupport.isCompact φ.tsupport_subset
  have h0 : ∀ ζ w, (ζ, w) ∉ discK n ×ˢ discK n → φ (ζ, w) = 0 := fun ζ w hz ↦
    image_eq_zero_of_notMem_tsupport fun h' ↦ hz (hn h')
  have hm : StronglyMeasurable fun w ↦ ∫ ζ, φ (ζ, w) ∂(κ w) :=
    StronglyMeasurable.integral_kernel_prod_right' (κ := κ) (f := fun x : ℂ × ℂ ↦ φ (x.2, x.1))
      (φ.continuous.comp (by fun_prop)).stronglyMeasurable
  have h1 : IntegrableOn (fun w ↦ ∫ ζ, φ (ζ, w) ∂(κ w)) (discK n) := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    refine lt_of_le_of_lt (lintegral_mono fun w ↦ (?_ : _ ≤ ENNReal.ofReal M * κ w (discK n))) ?_
    · refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
      rw [← lintegral_indicator_const (measurableSet_discK n)]
      refine lintegral_mono fun ζ ↦ ?_
      by_cases hζ : ζ ∈ discK n
      · rw [indicator_of_mem hζ, ← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hM _)
      · rw [h0 _ _ fun h' ↦ hζ h'.1]; simp
    · rw [lintegral_const_mul _ (κ.measurable_coe (measurableSet_discK n))]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (h.lintegral_lt_top _ (discK_subset n) (isCompact_discK n))
  refine h1.of_forall_sdiff_eq_zero measurableSet_disc fun w hw ↦ ?_
  simp [h0 _ w fun h' ↦ hw.2 h'.2]

theorem integral_dz_zero (φ : 𝓓(bidisc, ℂ)) (l : Fin 2) : ∫ z, dz l φ z = 0 := by
  have := integral_mul_dz_eq (f := fun _ ↦ 1) contDiff_const
    (φ.contDiff.of_le (by simp)) φ.hasCompactSupport l
  simpa [dz] using this

theorem integral_dzbar_zero (φ : 𝓓(bidisc, ℂ)) (l : Fin 2) : ∫ z, dzbar l φ z = 0 := by
  have := integral_mul_dzbar_eq (f := fun _ ↦ 1) contDiff_const
    (φ.contDiff.of_le (by simp)) φ.hasCompactSupport l
  simpa [dzbar] using this

def intL : 𝓓(bidisc, ℂ) →ₗ[ℂ] ℂ where
  toFun φ := ∫ z, φ z
  map_add' φ ψ := integral_add (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport)
    (ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport)
  map_smul' a φ := integral_const_mul a _

/-- `i dz₁ ∧ dz̄₁`. -/
def stdCurrent : ClosedPositiveCurrent where
  coeff j k := if j = 0 ∧ k = 0 then intL else 0
  nonneg φ hφ ξ := by
    have h : 0 ≤ intL φ := integral_nonneg hφ
    simp [Fin.sum_univ_two]
    rw [Complex.mul_conj]
    exact mul_nonneg (Complex.zero_le_real.2 (Complex.normSq_nonneg _)) h
  closed_dz j k l φ := by
    have h (l) : intL (testDz l φ) = 0 := integral_dz_zero φ l
    fin_cases j <;> fin_cases k <;> fin_cases l <;> simp [h]
  closed_dzbar j k l φ := by
    have h (l) : intL (testDzbar l φ) = 0 := integral_dzbar_zero φ l
    fin_cases j <;> fin_cases k <;> fin_cases l <;> simp [h]

theorem setIntegral_test (φ : 𝓓(bidisc, ℂ)) :
    ∫ z in (bidisc : Set (ℂ × ℂ)), φ z = ∫ z, φ z := by
  simpa using setIntegral_mul_test (fun _ ↦ 1) φ

/-- Its slices are Lebesgue measure and `0`. -/
theorem isSlicing_std : IsSlicing stdCurrent (Kernel.const ℂ (volume.restrict disc)) 0 where
  left :=
    { measure_compl := fun w ↦ by simp [measurableSet_disc.compl]
      lt_top := fun w K _ hK ↦ by
        simpa using (Measure.restrict_apply_le _ _).trans_lt hK.measure_lt_top
      lintegral_lt_top := fun K _ hK ↦ by
        simp only [Kernel.const_apply, setLIntegral_const]
        exact ENNReal.mul_lt_top ((Measure.restrict_apply_le _ _).trans_lt hK.measure_lt_top)
          hK.measure_lt_top }
  right :=
    { measure_compl := fun w ↦ by simp
      lt_top := fun w K _ hK ↦ by simp
      lintegral_lt_top := fun K _ hK ↦ by simp }
  coeff_left φ := by
    have hi : Integrable (φ : ℂ × ℂ → ℂ) ((volume.restrict disc).prod (volume.restrict disc)) := by
      rw [← restrict_bidisc]
      exact (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).integrableOn
    simp only [Kernel.const_apply]
    rw [← integral_prod_symm _ hi, ← restrict_bidisc, setIntegral_test]
    simp [stdCurrent, intL]
  coeff_right φ := by simp [stdCurrent]

theorem sliceMass_std (ε : ℝ) (z : ℂ × ℂ) :
    sliceMass (Kernel.const ℂ (volume.restrict disc)) 0 ε z = volume (pdisc ε z.1) := by
  simp only [sliceMass, Kernel.const_apply]
  rw [Measure.restrict_eq_self _ (pdisc_subset_disc ε z.1)]
  simp

/-- `|z₁|²` solves `i∂∂̄u = i dz₁ ∧ dz̄₁`. -/
theorem isSolution_std : IsSolution stdCurrent fun z ↦ ‖z.1‖ ^ 2 where
  locallyIntegrableOn := (Continuous.locallyIntegrable (by fun_prop)).locallyIntegrableOn _
  coeff_eq j k φ := by
    have hu : ContDiff ℝ 2 fun z : ℂ × ℂ ↦ z.1 * conj z.1 :=
      contDiff_fst.mul (Complex.conjCLE.contDiff.comp contDiff_fst)
    have e : ∀ z : ℂ × ℂ, ((‖z.1‖ ^ 2 : ℝ) : ℂ) = z.1 * conj z.1 := fun z ↦ by
      rw [Complex.mul_conj']; push_cast; rfl
    have hD : ∀ z : ℂ × ℂ, HasFDerivAt (𝕜 := ℝ) (fun z : ℂ × ℂ ↦ z.1 * conj z.1)
        (z.1 • (Complex.conjCLE.toContinuousLinearMap.comp (.fst ℝ ℂ ℂ)) +
          conj z.1 • (.fst ℝ ℂ ℂ)) z := fun z ↦
      hasFDerivAt_fst.mul (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp z hasFDerivAt_fst)
    have h1 : dz j (fun z : ℂ × ℂ ↦ z.1 * conj z.1) = fun z ↦ if j = 0 then conj z.1 else 0 := by
      ext z
      rw [dz, (hD z).fderiv]
      fin_cases j
      · simp [dir]
        linear_combination (z.1 - conj z.1) / 2 * Complex.I_sq
      · simp [dir]
    have hD2 : ∀ z : ℂ × ℂ, HasFDerivAt (𝕜 := ℝ) (fun z : ℂ × ℂ ↦ conj z.1)
        (Complex.conjCLE.toContinuousLinearMap.comp (.fst ℝ ℂ ℂ)) z := fun z ↦
      (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp z hasFDerivAt_fst)
    have h2 : dzbar k (fun z : ℂ × ℂ ↦ if j = 0 then conj z.1 else 0) =
        fun _ ↦ if j = 0 ∧ k = 0 then 1 else 0 := by
      ext z
      fin_cases j
      · simp only [Fin.zero_eta, if_true, true_and]
        rw [dzbar, (hD2 z).fderiv]
        fin_cases k
        · simp [dir]
        · simp [dir]
      · simp [dzbar]
    have h3 := setIntegral_mul_test (fun z ↦ ((‖z.1‖ ^ 2 : ℝ) : ℂ)) (testDz j (testDzbar k φ))
    simp only [testDz_eval] at h3
    refine Eq.symm (h3.trans ?_)
    simp only [e]
    rw [integral_mul_dz_eq (hu.of_le (by norm_num)) ((testDzbar k φ).contDiff.of_le (by simp))
      (testDzbar k φ).hasCompactSupport, h1]
    have h4 := integral_mul_dzbar_eq (f := fun z : ℂ × ℂ ↦ if j = 0 then conj z.1 else 0)
      (by split_ifs
          · exact Complex.conjCLE.contDiff.comp contDiff_fst
          · exact contDiff_const) (φ.contDiff.of_le (by simp)) φ.hasCompactSupport k
    refine (congrArg Neg.neg h4).trans ?_
    rw [h2, neg_neg]
    by_cases hjk : j = 0 ∧ k = 0 <;> simp [stdCurrent, hjk, intL]

/-- Corollary 2.3 fails for `h = 0`: the hypothesis `h ≢ 0` is needed. -/
theorem crossCount_zero {ε : ℝ} (hε : 0 < ε) {z : ℂ × ℂ} (hz : z ∈ (bidisc : Set (ℂ × ℂ))) :
    crossCount (fun _ ↦ 0) ε z = ∞ := by
  have h : zeroCount (fun _ ↦ 0) (pdisc ε z.2) = ∞ := by
    refine ENNReal.tsum_eq_top_of_eq_top ⟨⟨z.2, hz.2, by simpa using hε⟩, ?_⟩
    have : analyticOrderAt (fun _ : ℂ ↦ (0 : ℂ)) z.2 = ⊤ := by
      rw [analyticOrderAt_eq_top]; simp
    simp [this]
  simp [crossCount, h]

/-- Multiplicities: `ζ²` has two zeros in `D_0`. -/
theorem zeroCount_sq {ε : ℝ} (hε : 0 < ε) : zeroCount (fun ζ ↦ ζ ^ 2) (pdisc ε 0) = 2 := by
  rw [zeroCount, tsum_eq_single ⟨0, by simp [disc], by simpa using hε⟩]
  · have : analyticOrderAt (fun ζ : ℂ ↦ ζ ^ 2) 0 = 2 := by
      have h := analyticOrderAt_pow (𝕜 := ℂ) (f := fun ζ ↦ ζ) (z₀ := 0) analyticAt_id 2
      have h1 : analyticOrderAt (fun ζ : ℂ ↦ ζ) 0 = 1 := by
        have := (analyticAt_id (𝕜 := ℂ) (z := (0 : ℂ))).analyticOrderAt_eq_natCast (n := 1)
        exact this.2 ⟨fun _ ↦ 1, analyticAt_const, one_ne_zero, by simp⟩
      rw [h1] at h
      simpa [Pi.pow_def] using h
    simp [this]
  · rintro ⟨a, ha⟩ hne
    have ha0 : a ≠ 0 := fun h ↦ hne (Subtype.ext h)
    have : analyticOrderAt (fun ζ : ℂ ↦ ζ ^ 2) a = 0 :=
      (analyticAt_id.pow 2).analyticOrderAt_eq_zero.2 (by simpa using ha0)
    simp [this]

/-- The junk value of the logarithm in Lemma 2.8 is harmless. -/
theorem diag_null (μ : Measure (ℂ × ℂ)) [SFinite μ] :
    ∀ᵐ z : ℂ × ℂ, μ {ζ | ζ.2 = z.2} = 0 := by
  have h := (Measure.countable_meas_level_set_pos (μ := μ) (g := Prod.snd) measurable_snd)
  have h1 : ∀ᵐ w : ℂ, μ {ζ | ζ.2 = w} = 0 := by
    filter_upwards [h.ae_notMem volume] with w hw
    simpa using hw
  exact Measure.quasiMeasurePreserving_snd.ae h1

/-- The inequality of p. 109 fails in Lean at `ζ = z`, so `hne` is needed. -/
example : ¬ Real.log (‖((0 : ℂ) - 0) / (1 - conj (0 : ℂ) * 0)‖ ^ 2) +
        (1 - ‖(0 : ℂ)‖ ^ 2) * (1 - ‖(0 : ℂ)‖ ^ 2) / ‖1 - conj (0 : ℂ) * 0‖ ^ 2 ≤
      -(1 / 2) * ((1 - ‖(0 : ℂ)‖ ^ 2) ^ 2 * (1 - ‖(0 : ℂ)‖ ^ 2) ^ 2 /
        ‖1 - conj (0 : ℂ) * 0‖ ^ 4) := by
  norm_num

/-- The remark after Theorem 2.4: for `p = 1` the two conditions agree. -/
theorem blaschke_iff {Θ : ClosedPositiveCurrent} {κ₁ κ₂ : Kernel ℂ ℂ} (hκ : IsSlicing Θ κ₁ κ₂)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∫⁻ z in (bidisc : Set (ℂ × ℂ)), sliceMass κ₁ κ₂ ε z < ∞ ↔
      (∫⁻ z₂ in disc, ∫⁻ ζ, ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2) ∂(κ₁ z₂)) +
        ∫⁻ z₁ in disc, ∫⁻ ζ, ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2) ∂(κ₂ z₁) < ∞ := by
  have h1 := theorem21 hκ le_rfl hε0 hε1
  simp only [ENNReal.rpow_one, ENNReal.ofReal_one, memLp_one_iff_integrable] at h1
  exact h1.symm.trans (theorem24 hκ)

end ZB.Rv1
end
```
