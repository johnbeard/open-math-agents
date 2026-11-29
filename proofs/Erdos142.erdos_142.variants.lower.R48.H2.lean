import OMAReductions.R_Erdos142_erdos_142_variants_lower_R48

/-!
# A power of the logarithm beats the first power

`N / (log N)^(1 + eps)` and `N / log N` differ by the factor `(log N)^(-eps)`,
which tends to zero. So the first is little-o of the second, and the little-o
constant `c` is met once `(log N)^eps >= 1 / c`.

`log N` increases without bound along `N`, so taking the power `eps` keeps it
increasing without bound, which is all the eventual lower bound needs.
-/

open Asymptotics Filter Real
open scoped Topology

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R48.H2 := by
  intro ε hε
  show (fun N : ℕ => (N : ℝ) / Real.log (N : ℝ) ^ (1 + ε)) =o[atTop]
    (fun N : ℕ => (N : ℝ) / Real.log (N : ℝ))
  rw [isLittleO_iff]
  intro c hc
  have hlogtop : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpowtop : Tendsto (fun N : ℕ => Real.log (N : ℝ) ^ ε) atTop atTop :=
    (tendsto_rpow_atTop hε).comp hlogtop
  filter_upwards [hpowtop.eventually_ge_atTop (1 / c), eventually_ge_atTop 2]
    with N hN hN2
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : (0 : ℕ) < N := by omega
    exact_mod_cast this
  have hA : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN2)
  have hAε : 0 < Real.log (N : ℝ) ^ ε := Real.rpow_pos_of_pos hA ε
  have hkey : 1 ≤ c * Real.log (N : ℝ) ^ ε := by
    have h1 : c * (1 / c) ≤ c * Real.log (N : ℝ) ^ ε :=
      mul_le_mul_of_nonneg_left hN (le_of_lt hc)
    have h2 : c * (1 / c) = 1 := by
      rw [mul_one_div, div_self (ne_of_gt hc)]
    rwa [h2] at h1
  have hstep : (1 : ℝ) / Real.log (N : ℝ) ^ ε ≤ c := (div_le_iff₀ hAε).mpr hkey
  have hNA : 0 < (N : ℝ) / Real.log (N : ℝ) := div_pos hNpos hA
  have hfin : (1 / Real.log (N : ℝ) ^ ε) * ((N : ℝ) / Real.log (N : ℝ)) ≤
      c * ((N : ℝ) / Real.log (N : ℝ)) :=
    mul_le_mul_of_nonneg_right hstep (le_of_lt hNA)
  have hsplit : Real.log (N : ℝ) ^ (1 + ε) = Real.log (N : ℝ) * Real.log (N : ℝ) ^ ε := by
    rw [Real.rpow_add hA, Real.rpow_one]
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (div_pos hNpos (by rw [hsplit]; positivity)),
    abs_of_pos hNA, hsplit]
  calc (N : ℝ) / (Real.log (N : ℝ) * Real.log (N : ℝ) ^ ε)
      = (1 / Real.log (N : ℝ) ^ ε) * ((N : ℝ) / Real.log (N : ℝ)) := by
        field_simp
    _ ≤ c * ((N : ℝ) / Real.log (N : ℝ)) := hfin
