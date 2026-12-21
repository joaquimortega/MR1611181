# M02 Operators
Files `ZeroSetsBidisk/Operators/ForelliRudin.lean`, `ZeroSetsBidisk/Operators.lean`. Depends on: M01, Tau Ceti (`rpow_lintegral_le_
measure_univ_rpow_mul`, `AEMeasurable.prodMk_left`). Provides: `lemma26` (pinned), the integral estimate, bounded operators, two
abstract estimates. **Status: completely proved, no `sorry`.**

## Overview, differences from the paper
The paper quotes Lemma 2.6 without proof and the integral estimate from Rudin. Both are proved here. The kernel `b` has the weight ρ
and exponent 3, so the operator is bounded also for p = 1. `pKer` = |1-ζ̄z|⁻² is the unweighted kernel, for 1 < p only (Lemma 2.8).

## Forelli–Rudin estimate (`lintegral_rho_rpow_div_le`)
∫_D ρ(w)^α/|1-w̄z|^β dm(w) ≤ Cρ(z)^{α+2-β}, α > -1, β > α+2.
1. Rotation (`lintegral_disc_rotate`): z may be replaced by r = |z|.
2. Polar coordinates w = se^{iθ}, |θ| < π. `add_abs_le_norm_one_sub`: (1-r)+(1-s)+|θ| ≤ 8π|1-w̄r|, from
   |1-w̄r|² = (1-sr)²+2sr(1-cos θ), 1-cos θ ≥ 2θ²/π² (`Real.cos_le_one_sub_mul_cos_sq`), cases sr ≥ 1/2, sr ≤ 1/2.
3. Put κ = (β-α-2)/2, a = α+1+κ, b = 1+κ, a+b = β. With δ = 1-r, u = 1-s:
   (δ+u+|θ|)^{-β} ≤ (δ+u)^{-a}(δ+|θ|)^{-b} and ρ(w)^α ≤ 2^{|α|}u^α (`rho_rpow_div_le_mul`), so the integral is at most a product.
4. ∫₀^∞ u^α(δ+u)^{-a}du ≤ (1/(α+1)+1/(a-α-1))δ^{α+1-a} (split at δ), and the same with α = 0 in θ. Exponents add to α+2-β.
5. ρ(z)/2 ≤ δ.

## `lemma26`
Kf = ∫ (K^{1/p} f/h)(K^{1/q} h) ≤ (∫K f^p h^{-p})^{1/p}(C h(x)^q)^{1/q}; raise to p, integrate, Tonelli, second hypothesis:
total constant C^{p/q}·C = C^p. All in ℝ≥0∞ (0 < h < ∞ is used for h·h⁻¹ = 1).

## Bounded operators
* Rows and columns with weights ρ^{-s}: `lintegral_bKer_row_le` (0<s<2), `lintegral_bKer_col_le` (0≤s<1), `lintegral_pKer_*` (0<s<1).
* `exists_lintegral_rpow_le_of_schur`: Lemma 2.6 with h = ρ^{-1/(pq)} on D (1 outside): h^q = ρ^{-1/p}, h^p = ρ^{-1/q}.
* `lintegral_bKer_rpow_le` (contract): p > 1 by the previous item; p = 1 by Tonelli and the column bound with s = 0.
  The primed versions admit a.e. measurable g (needed for g = |u|).
* `lintegral_average_rpow_le`: ρ(z)⁻² ≤ 4B⁵·b(w,z) for w ∈ D_z(r), B = 2/(1-r²).
* `_fst`, `_snd`: the same on D², by `lintegral_rpow_prod_fst_le/_snd_le` (only `lintegral_prod_le`, so no measurability of the image).

## Abstract estimates
* `lintegral_le_of_le_average`: K(ζ) ≤ C∫_{E_ζ}k dm for μ-a.e. ζ ⇒ ∫K dμ ≤ C∫k(η)μ(E^η)dm(η).
* `lintegral_near_rpow_le` (pp. 114–116 at once, for D and D²): E' ⊆ E relations such that (ζ,z),(ζ,η) ∈ E' ⇒ E'^z ⊆ E^η, and
  ∫_{E'_ζ}(vL(ζ,·))^p dm ≤ C∫_{E'_ζ}v^p dm. Then ∫(v(z)∫_{E'^z}L(ζ,z)dμ(ζ))^p dm(z) ≤ C∫(v(z)μ(E^z))^p dm(z).
  Proof: Hölder gives v^pμ(E'^z)^{p-1}∫_{E'^z}L^p dμ; Tonelli; for fixed ζ, μ(E'^z)^{p-1} ≤ inf_{η∈E'_ζ}μ(E^η)^{p-1}
  (`lintegral_fiber_le`); Tonelli back; E'^η ⊆ E^η. For p = 1 the powers are 1.

## NOTEBOOK candidates
* p. 108: "properly chosen β, -1 < β < 0" is explicit: h = (ρ₁ρ₂)^{-1/(pq)}. (Simplification.)

## Requests
None.

## Lean statements

### `Operators/ForelliRudin.lean`
```lean
theorem lintegral_Ioi_rpow_mul_le {α a δ : ℝ} (hα : -1 < α) (ha : α + 1 < a) (hδ : 0 < δ) :
    ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (u ^ α * (δ + u) ^ (-a)) ≤
      ENNReal.ofReal ((1 / (α + 1) + 1 / (a - α - 1)) * δ ^ (α + 1 - a))

theorem lintegral_abs_rpow_le {b δ : ℝ} (hb : 1 < b) (hδ : 0 < δ) :
    ∫⁻ θ : ℝ, ENNReal.ofReal ((δ + |θ|) ^ (-b)) ≤
      ENNReal.ofReal (2 * (1 + 1 / (b - 1)) * δ ^ (1 - b))

theorem add_abs_le_norm_one_sub {s r θ : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hθ : |θ| ≤ Real.pi) :
    (1 - r) + (1 - s) + |θ| ≤ 8 * Real.pi *
      ‖1 - conj ((s : ℂ) * (Real.cos θ + Real.sin θ * Complex.I)) * (r : ℂ)‖

theorem rho_rpow_div_le_mul {α a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {s r θ : ℝ} (hs0 : 0 < s)
    (hs1 : s < 1) (hr0 : 0 ≤ r) (hr1 : r < 1) (hθ : |θ| ≤ Real.pi) :
    s * (rho ((s : ℂ) * (Real.cos θ + Real.sin θ * Complex.I)) ^ α /
      ‖1 - conj ((s : ℂ) * (Real.cos θ + Real.sin θ * Complex.I)) * (r : ℂ)‖ ^ (a + b)) ≤
    2 ^ |α| * (8 * Real.pi) ^ (a + b) *
      ((1 - s) ^ α * ((1 - r) + (1 - s)) ^ (-a) * ((1 - r) + |θ|) ^ (-b))

theorem lintegral_rho_rpow_div_real_le {α a b : ℝ} (hα : -1 < α) (ha : α + 1 < a) (hb : 1 < b)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∫⁻ w in disc, ENNReal.ofReal (rho w ^ α / ‖1 - conj w * (r : ℂ)‖ ^ (a + b)) ≤
      ENNReal.ofReal (2 ^ |α| * (8 * Real.pi) ^ (a + b) *
        (1 / (α + 1) + 1 / (a - α - 1)) * (2 * (1 + 1 / (b - 1))) *
        (1 - r) ^ (α + 2 - (a + b)))

theorem lintegral_disc_rotate (f : ℝ → ℝ → ℝ≥0∞) (z : ℂ) :
    ∫⁻ w in disc, f (rho w) ‖1 - conj w * z‖ =
      ∫⁻ w in disc, f (rho w) ‖1 - conj w * ((‖z‖ : ℝ) : ℂ)‖

theorem lintegral_rho_rpow_div_le {α β : ℝ} (hα : -1 < α) (hβ : α + 2 < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ disc, ∫⁻ w in disc,
      ENNReal.ofReal (rho w ^ α / ‖1 - conj w * z‖ ^ β) ≤
        ENNReal.ofReal (C * rho z ^ (α + 2 - β))
```

### `Operators.lean`
```lean
theorem lemma26 {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ] {K : X → X → ℝ≥0∞}
    (hK : Measurable (Function.uncurry K)) {p q : ℝ} (hpq : p.HolderConjugate q) {C : ℝ≥0∞}
    {h : X → ℝ≥0∞} (hh : Measurable h) (hh0 : ∀ x, h x ≠ 0) (hh1 : ∀ x, h x ≠ ∞)
    (h₁ : ∀ᵐ x ∂μ, ∫⁻ y, K x y * h y ^ q ∂μ ≤ C * h x ^ q)
    (h₂ : ∀ᵐ y ∂μ, ∫⁻ x, K x y * h x ^ p ∂μ ≤ C * h y ^ p) {f : X → ℝ≥0∞}
    (hf : AEMeasurable f μ) :
    ∫⁻ x, (∫⁻ y, K x y * f y ∂μ) ^ p ∂μ ≤ C ^ p * ∫⁻ x, f x ^ p ∂μ

theorem lintegral_rpow_prod_fst_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν] {T : (X → ℝ≥0∞) → X → ℝ≥0∞} {p : ℝ}
    {C : ℝ≥0∞} (hT : ∀ g, AEMeasurable g μ → ∫⁻ x, T g x ^ p ∂μ ≤ C * ∫⁻ x, g x ^ p ∂μ)
    {G : X × Y → ℝ≥0∞} (hG : AEMeasurable G (μ.prod ν)) :
    ∫⁻ z, T (fun x ↦ G (x, z.2)) z.1 ^ p ∂μ.prod ν ≤ C * ∫⁻ z, G z ^ p ∂μ.prod ν

theorem lintegral_rpow_prod_snd_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν] {T : (Y → ℝ≥0∞) → Y → ℝ≥0∞} {p : ℝ}
    {C : ℝ≥0∞} (hT : ∀ g, AEMeasurable g ν → ∫⁻ y, T g y ^ p ∂ν ≤ C * ∫⁻ y, g y ^ p ∂ν)
    {G : X × Y → ℝ≥0∞} (hG : AEMeasurable G (μ.prod ν)) :
    ∫⁻ z, T (fun y ↦ G (z.1, y)) z.2 ^ p ∂μ.prod ν ≤ C * ∫⁻ z, G z ^ p ∂μ.prod ν

theorem lintegral_le_of_le_average {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {m : Measure Y} [SFinite μ] [SFinite m] {E : Set (X × Y)}
    (hE : MeasurableSet E) {K : X → ℝ≥0∞} {k : Y → ℝ≥0∞} (hk : Measurable k) {C : ℝ≥0∞}
    (h : ∀ᵐ ζ ∂μ, K ζ ≤ C * ∫⁻ η, E.indicator (fun x ↦ k x.2) (ζ, η) ∂m) :
    ∫⁻ ζ, K ζ ∂μ ≤ C * ∫⁻ η, k η * μ {ζ | (ζ, η) ∈ E} ∂m

theorem lintegral_fiber_le {X : Type*} [MeasurableSpace X] {m : Measure X} {S : Set X}
    (hS : MeasurableSet S) {a b f g : X → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    {C : ℝ≥0∞} (hab : ∀ z ∈ S, ∀ η ∈ S, a z ≤ b η)
    (h : ∫⁻ z in S, f z ∂m ≤ C * ∫⁻ η in S, g η ∂m) :
    ∫⁻ z in S, a z * f z ∂m ≤ C * ∫⁻ η in S, b η * g η ∂m

theorem lintegral_near_rpow_le {X : Type*} [MeasurableSpace X] {μ m : Measure X} [SFinite μ]
    [SFinite m] {E' E : Set (X × X)} (hE' : MeasurableSet E') (hE : MeasurableSet E)
    {L : X × X → ℝ≥0∞} (hL : Measurable L) {v : X → ℝ≥0∞} (hv : Measurable v) {p : ℝ}
    (hp : 1 ≤ p) {C : ℝ≥0∞}
    (hsub : ∀ ζ z η, (ζ, z) ∈ E' → (ζ, η) ∈ E' → {x | (x, z) ∈ E'} ⊆ {x | (x, η) ∈ E})
    (hC : ∀ ζ, ∫⁻ z in {z | (ζ, z) ∈ E'}, (v z * L (ζ, z)) ^ p ∂m ≤
      C * ∫⁻ η in {η | (ζ, η) ∈ E'}, v η ^ p ∂m) :
    ∫⁻ z, (v z * ∫⁻ ζ in {ζ | (ζ, z) ∈ E'}, L (ζ, z) ∂μ) ^ p ∂m ≤
      C * ∫⁻ z, (v z * μ {x | (x, z) ∈ E}) ^ p ∂m

@[expose] noncomputable def pKer (ζ z : ℂ) : ℝ≥0∞

@[fun_prop]
theorem measurable_norm_one_sub : Measurable fun x : ℂ × ℂ ↦ ‖1 - conj x.1 * x.2‖

@[fun_prop]
theorem measurable_rho : Measurable rho

theorem measurable_bKer : Measurable (Function.uncurry bKer)

theorem measurable_pKer : Measurable (Function.uncurry pKer)

theorem measurable_pKer_comp {α : Type*} [MeasurableSpace α] {f g : α → ℂ} (hf : Measurable f)
    (hg : Measurable g) : Measurable fun x ↦ pKer (f x) (g x)

theorem measurable_bKer_comp {α : Type*} [MeasurableSpace α] {f g : α → ℂ} (hf : Measurable f)
    (hg : Measurable g) : Measurable fun x ↦ bKer (f x) (g x)

theorem pKer_comm (ζ z : ℂ) : pKer ζ z = pKer z ζ

theorem exists_lintegral_rho_div_le {α : ℝ} {n : ℕ} (hα : -1 < α) (hn : α + 2 < n) :
    ∃ C : ℝ≥0, ∀ z ∈ disc, ∫⁻ w in disc,
      ENNReal.ofReal (rho w ^ α / ‖1 - conj w * z‖ ^ n) ≤
        C * ENNReal.ofReal (rho z ^ (α + 2 - n))

theorem lintegral_bKer_row_le {s : ℝ} (hs0 : 0 < s) (hs1 : s < 2) :
    ∃ C : ℝ≥0, ∀ z ∈ disc, ∫⁻ w in disc, bKer w z * ENNReal.ofReal (rho w ^ (-s)) ≤
      C * ENNReal.ofReal (rho z ^ (-s))

theorem lintegral_bKer_col_le {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    ∃ C : ℝ≥0, ∀ w ∈ disc, ∫⁻ z in disc, bKer w z * ENNReal.ofReal (rho z ^ (-s)) ≤
      C * ENNReal.ofReal (rho w ^ (-s))

theorem lintegral_pKer_row_le {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ C : ℝ≥0, ∀ z ∈ disc, ∫⁻ w in disc, pKer w z * ENNReal.ofReal (rho w ^ (-s)) ≤
      C * ENNReal.ofReal (rho z ^ (-s))

theorem lintegral_pKer_col_le {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ C : ℝ≥0, ∀ w ∈ disc, ∫⁻ z in disc, pKer w z * ENNReal.ofReal (rho z ^ (-s)) ≤
      C * ENNReal.ofReal (rho w ^ (-s))

theorem exists_lintegral_rpow_le_of_schur {K : ℂ → ℂ → ℝ≥0∞} (hK : Measurable (Function.uncurry K))
    (hrow : ∀ s : ℝ, 0 < s → s < 1 → ∃ C : ℝ≥0, ∀ z ∈ disc,
      ∫⁻ w in disc, K w z * ENNReal.ofReal (rho w ^ (-s)) ≤ C * ENNReal.ofReal (rho z ^ (-s)))
    (hcol : ∀ s : ℝ, 0 < s → s < 1 → ∃ C : ℝ≥0, ∀ w ∈ disc,
      ∫⁻ z in disc, K w z * ENNReal.ofReal (rho z ^ (-s)) ≤ C * ENNReal.ofReal (rho w ^ (-s)))
    {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ≥0, ∀ g : ℂ → ℝ≥0∞, AEMeasurable g (volume.restrict disc) →
      ∫⁻ z in disc, (∫⁻ w in disc, K w z * g w) ^ p ≤ C * ∫⁻ z in disc, g z ^ p

theorem exists_lintegral_le_of_col {K : ℂ → ℂ → ℝ≥0∞} (hK : Measurable (Function.uncurry K))
    {C : ℝ≥0} (hcol : ∀ w ∈ disc, ∫⁻ z in disc, K w z ≤ C) {g : ℂ → ℝ≥0∞}
    (hg : AEMeasurable g (volume.restrict disc)) :
    ∫⁻ z in disc, ∫⁻ w in disc, K w z * g w ≤ C * ∫⁻ z in disc, g z

theorem lintegral_bKer_rpow_le' {p : ℝ} (hp : 1 ≤ p) :
    ∃ C : ℝ≥0, ∀ g : ℂ → ℝ≥0∞, AEMeasurable g (volume.restrict disc) →
      ∫⁻ z in disc, (∫⁻ w in disc, bKer w z * g w) ^ p ≤ C * ∫⁻ z in disc, g z ^ p

theorem lintegral_bKer_rpow_le {p : ℝ} (hp : 1 ≤ p) :
    ∃ C : ℝ≥0, ∀ g : ℂ → ℝ≥0∞, Measurable g →
      ∫⁻ z in disc, (∫⁻ w in disc, bKer w z * g w) ^ p ≤ C * ∫⁻ z in disc, g z ^ p

theorem lintegral_pKer_rpow_le {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ≥0, ∀ g : ℂ → ℝ≥0∞, AEMeasurable g (volume.restrict disc) →
      ∫⁻ z in disc, (∫⁻ w in disc, pKer w z * g w) ^ p ≤ C * ∫⁻ z in disc, g z ^ p

theorem lintegral_average_rpow_le' {p : ℝ} (hp : 1 ≤ p) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ C : ℝ≥0, ∀ g : ℂ → ℝ≥0∞, AEMeasurable g (volume.restrict disc) →
      ∫⁻ z in disc, (ENNReal.ofReal ((rho z ^ 2)⁻¹) * ∫⁻ w in pdisc r z, g w) ^ p ≤
        C * ∫⁻ z in disc, g z ^ p

theorem lintegral_average_rpow_le {p : ℝ} (hp : 1 ≤ p) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ C : ℝ≥0, ∀ g : ℂ → ℝ≥0∞, Measurable g →
      ∫⁻ z in disc, (ENNReal.ofReal ((rho z ^ 2)⁻¹) * ∫⁻ w in pdisc r z, g w) ^ p ≤
        C * ∫⁻ z in disc, g z ^ p

theorem restrict_bidisc : (volume.restrict (bidisc : Set (ℂ × ℂ)) : Measure (ℂ × ℂ)) =
    (volume.restrict disc).prod (volume.restrict disc)

theorem lintegral_bKer_rpow_le_fst {p : ℝ} (hp : 1 ≤ p) :
    ∃ C : ℝ≥0, ∀ G : ℂ × ℂ → ℝ≥0∞, AEMeasurable G (volume.restrict bidisc) →
      ∫⁻ z in (bidisc : Set (ℂ × ℂ)), (∫⁻ w in disc, bKer w z.1 * G (w, z.2)) ^ p ≤
        C * ∫⁻ z in (bidisc : Set (ℂ × ℂ)), G z ^ p

theorem lintegral_bKer_rpow_le_snd {p : ℝ} (hp : 1 ≤ p) :
    ∃ C : ℝ≥0, ∀ G : ℂ × ℂ → ℝ≥0∞, AEMeasurable G (volume.restrict bidisc) →
      ∫⁻ z in (bidisc : Set (ℂ × ℂ)), (∫⁻ w in disc, bKer w z.2 * G (z.1, w)) ^ p ≤
        C * ∫⁻ z in (bidisc : Set (ℂ × ℂ)), G z ^ p

theorem lintegral_average_rpow_le_fst {p : ℝ} (hp : 1 ≤ p) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ C : ℝ≥0, ∀ G : ℂ × ℂ → ℝ≥0∞, AEMeasurable G (volume.restrict bidisc) →
      ∫⁻ z in (bidisc : Set (ℂ × ℂ)),
        (ENNReal.ofReal ((rho z.1 ^ 2)⁻¹) * ∫⁻ w in pdisc r z.1, G (w, z.2)) ^ p ≤
        C * ∫⁻ z in (bidisc : Set (ℂ × ℂ)), G z ^ p

theorem lintegral_average_rpow_le_snd {p : ℝ} (hp : 1 ≤ p) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ C : ℝ≥0, ∀ G : ℂ × ℂ → ℝ≥0∞, AEMeasurable G (volume.restrict bidisc) →
      ∫⁻ z in (bidisc : Set (ℂ × ℂ)),
        (ENNReal.ofReal ((rho z.2 ^ 2)⁻¹) * ∫⁻ w in pdisc r z.2, G (z.1, w)) ^ p ≤
        C * ∫⁻ z in (bidisc : Set (ℂ × ℂ)), G z ^ p
```
