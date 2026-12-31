module

public import SparseLaw.Agenda.Remarks
public import SparseLaw.Slope.PoissonRadialBound
public import SparseLaw.Slope.TaylorLawRead

@[expose] public section


/-! # Direct envelopes uniform in degree for marked Poisson lists

The upper bound s ≤ 2(d−1) keeps both deletion factors bounded
without a separate limit argument at degree one. -/
open MeasureTheory Set Real Filter Topology
noncomputable section
namespace SparseLaw.Slope.LogInsert.Lists
open Slightly Inward Weak
variable (L : Lists) {D : ℝ}

lemma survival_scale : L.s / ((L.d:ℝ)-1) ≤ 2 :=
  (div_le_iff₀ (sub_pos.mpr L.hd)).mpr
    (Agenda.root_bounds (ε := (L.d:ℝ)-1) L.hs (by simpa using L.surv)).2

lemma gap_scale : L.s < 1-L.r := by
  have e := (extinction_margin L.hd L.hs L.surv).1
  have a : 0 < 1-L.s := L.chi ▸ exp_pos _
  unfold r skipProb
  linarith only [mul_lt_mul_of_pos_right e a]

lemma speed_envelope : ((L.d:ℝ)-1)/(1-L.r) ≤ L.d := by
  have e := (extinction_margin L.hd L.hs L.surv).1
  rw [div_le_iff₀ (sub_pos.mpr L.lt)]
  linarith only [e,mul_lt_mul_of_pos_left L.gap_scale L.dp]

lemma charge_bound (h : (L.d:ℝ) ≤ D) (i : ℕ) : L.charge i ≤ 2 * D^i := by
  have h₁ := L.hs
  have h₂ := L.dp
  have l : L.s ≤ 1 := by linarith [L.chi,exp_pos (-(L.d*L.s))]
  have q := sub_pos.mpr L.lt
  have t : L.scale*L.s ≤ L.d := by
    rw [scale,div_mul_eq_mul_div,div_le_iff₀ q]
    exact mul_le_mul_of_nonneg_left L.gap_scale.le h₂.le
  match i with
  | 0 => rw [charge_zero]; norm_num
  | 1 =>
    rw [charge_one,total,pow_one]
    calc
      _ ≤ L.scale*(2*L.s) := mul_le_mul_of_nonneg_left (by nlinarith) L.sp.le
      _ ≤ 2*D := by linarith
  | i+2 =>
    rw [charge_more,pow_add]
    have j := (mul_le_of_le_one_right h₂.le l).trans h
    have v : (L.d:ℝ)*L.s ≥ 0 := by positivity
    calc
      _ ≤ D^i * D * D := by have := L.sp; have := h₂.trans_le h; have ht := t.trans h; gcongr
      _ ≤ _ := by have := h₂.trans_le h; nlinarith [show 0 ≤ D^i*D^2 by positivity]

lemma radialCharge_table (h : (L.d:ℝ) ≤ D) (i : ℕ) :
    L.radialCharge i ≤ (if i = 1 then 8 else 4) * D^i := by
  have b := L.survival_scale
  have a := sub_pos.mpr L.hd
  have r := L.hs
  have w := L.dp
  have g : L.s ≤ 1 := by linarith [L.chi,exp_pos (-(L.d*L.s))]
  have p : (L.s/((L.d:ℝ)-1))^2 ≤ 4 := by
    nlinarith [show 0 ≤ L.s/((L.d:ℝ)-1) by positivity]
  match i with
  | 0 =>
    rw [radialCharge,radialMass,pow_zero,pow_zero,mul_one,one_div,inv_mul_eq_div,← div_pow]
    exact p.trans (by norm_num)
  | 1 =>
    rw [ite_eq_left rfl,radialCharge,radialMass,pow_one,pow_one]
    calc
      _ = (L.d:ℝ)*(2-L.s)*(L.s/(L.d-1))^2 := by rw [div_pow]; ring
      _ ≤ D * 2 * 4 := by gcongr <;> linarith
      _ = _ := by ring
  | i+2 =>
    rw [ite_eq_right (by omega : i+2 ≠ 1),radialCharge,radialMass,mul_one,pow_add,pow_add]
    have v := (mul_le_of_le_one_right w.le g).trans h
    calc
      _ = (L.d*L.s)^i * (L.d:ℝ)^2 * (L.s/(L.d-1))^2 := by rw [div_pow]; ring
      _ ≤ D^i * D^2 * 4 := by have := w.trans_le h; gcongr
      _ = _ := by ring

lemma radialCharge_bound (h : (L.d:ℝ) ≤ D) (i : ℕ) : L.radialCharge i ≤ 8 * D^i := by
  have := L.dp.trans_le h
  exact (L.radialCharge_table h i).trans
    (mul_le_mul_of_nonneg_right (by split <;> norm_num) (by positivity))

end SparseLaw.Slope.LogInsert.Lists
