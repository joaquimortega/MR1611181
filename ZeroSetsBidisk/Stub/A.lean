/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ZeroSetsBidisk.KernelDefs

/-! Interface of M04 used by `Potentials.lean` (temporary, removed at integration). -/

public section

open scoped ComplexConjugate

namespace ZB

/-- (K3) for `m`, as stated by the author of M04 (`Kernels.lean`). -/
theorem abs_mKer_le {ζ z : ℂ} (hζ : ζ ∈ disc) (hz : z ∈ disc) :
    |mKer ζ z| ≤ 5 * (rho ζ ^ 3 / ‖1 - conj ζ * z‖ ^ 3) *
      (1 + Real.log (‖1 - conj ζ * z‖ ^ 2 / ‖ζ - z‖ ^ 2)) := by
  sorry

end ZB
