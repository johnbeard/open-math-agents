import OMAReductions.R_Erdos142_erdos_142_variants_lower_R22

/-!
# A constant is little-o of `N / log N`

The split `lower.R22` isolates the analytic ingredient it uses for the length-two
case: `N / log N` grows without bound, so the constant function is negligible
against it.

Writing `c` for the little-o constant, `1 ≤ c * (N / log N)` is exactly
`log N ≤ c * N`, and `log N / N → 0` supplies that bound eventually. The limit
comes from `Real.isLittleO_log_id_atTop`, transferred to `ℕ` along the coercion.
-/

open Asymptotics Filter Real
open scoped Topology

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R22.H3 := by
  have hlog : (fun n : ℕ => Real.log (n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ)) :=
    Real.isLittleO_log_id_atTop.comp_tendsto tendsto_natCast_atTop_atTop
  have hquot : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    hlog.tendsto_div_nhds_zero
  show (fun _ : ℕ => (1 : ℝ)) =o[atTop] (fun N : ℕ => (N : ℝ) / Real.log (N : ℝ))
  rw [isLittleO_iff]
  intro c hc
  filter_upwards [hquot.eventually (eventually_lt_nhds hc), eventually_ge_atTop 2]
    with n hn hn2
  have hnpos : (0 : ℝ) < (n : ℝ) := by
    have : (0 : ℕ) < n := by omega
    exact_mod_cast this
  have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
  have hden : 0 < (n : ℝ) / Real.log (n : ℝ) := div_pos hnpos hlogpos
  have hbound : Real.log (n : ℝ) < c * (n : ℝ) := by
    have := (div_lt_iff₀ hnpos).mp hn
    linarith
  have h1 : 1 < c * ‖(n : ℝ) / Real.log (n : ℝ)‖ := by
    rw [Real.norm_eq_abs, abs_of_pos hden]
    have h2 : (1 : ℝ) < c * (n : ℝ) / Real.log (n : ℝ) :=
      (lt_div_iff₀ hlogpos).mpr (by simpa using hbound)
    calc (1 : ℝ) < c * (n : ℝ) / Real.log (n : ℝ) := h2
      _ = c * ((n : ℝ) / Real.log (n : ℝ)) := by ring
  simpa using le_of_lt h1
