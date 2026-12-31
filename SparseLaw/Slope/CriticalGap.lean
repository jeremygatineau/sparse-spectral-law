module

public import SparseLaw.Slope.CriticalMass
public import Mathlib.Analysis.Calculus.DSlope

@[expose] public section


/-! # Retaining a margin of order survival

For q = 1 − εx, the linear term of the deletion factor is
1 + max(0,r(x−1)). Taking the mass above the cutoff at least a times survival removes
2a in the same units. This works for both signs when r |x−1| < 1.
-/
open MeasureTheory Filter Topology Set Real
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slope.Survival.Critical
open LogInsert LogInsert.Power
variable {x : ℝ} (P : Critical x)

lemma dq :
    Tendsto (fun n => ((P.d n:ℝ)*(P.p n:ℝ)-1)/P.ε n) atTop (𝓝 (1-x)) := by
  refine (P.q_limit.sub P.price).congr fun n => ?_
  have p := P.eps n
  unfold ε at *
  field_simp
  ring

lemma gain_limit (r : ℝ) :
    Tendsto (fun n => (gain (P.d n) (P.p n) r-1)/P.ε n) atTop (𝓝 (max 0 (r*(x-1)))) := by
  let f := fun y : ℝ => y ^ (-r)
  have D : HasDerivAt f (-r) 1 := by
    simpa [f] using Real.hasDerivAt_rpow_const (p := -r) (x := 1) (.inl one_ne_zero)
  have T := P.degree.mul P.q_limit
  rw [one_mul] at T
  have S := (continuousAt_dslope_same.mpr D.differentiableAt).tendsto.comp T
  rw [dslope_same,D.deriv] at S
  have L := (tendsto_const_nhds (x := (0:ℝ))).max (S.mul P.dq)
  rw [show -r*(1-x) = r*(x-1) by ring] at L
  refine L.congr fun n => ?_
  let y := (P.d n:ℝ)*(P.p n:ℝ)
  have j := sub_smul_dslope f 1 y
  rw [smul_eq_mul,show f 1 = 1 by simp [f],mul_comm] at j
  change max 0 (dslope f 1 y * ((y-1)/P.ε n)) = (max 1 ((1/y)^r)-1)/P.ε n
  rw [← mul_div_assoc,j,one_div,← Real.rpow_neg_eq_inv_rpow,← max_sub_sub_right,← max_div_div_right (P.eps n).le]
  simp [f]

lemma multiplier_limit (r : ℝ) :
    Tendsto (fun n => ((P.b n).multiplier (P.b n).q r - 1)/P.ε n)
      atTop (𝓝 (1+max 0 (r*(x-1)))) := by
  have L := (P.degree.mul (P.gain_limit r)).const_add 1
  rw [one_mul] at L
  refine L.congr fun n => ?_
  change 1 + (P.d n:ℝ)*((gain (P.d n) (P.p n) r-1)/P.ε n) =
    ((P.d n:ℝ)*gain (P.d n) (P.p n) r - 1)/P.ε n
  have h := P.eps n
  unfold ε at *
  field_simp
  ring

lemma gap_limit (a r : ℝ) :
    Tendsto (fun n => (1 - (1-a*P.s n)*(P.b n).multiplier (P.b n).q r)/P.s n)
      atTop (𝓝 (a-(1+max 0 (r*(x-1)))/2)) := by
  let m := fun n => (P.b n).multiplier (P.b n).q r
  have A := P.multiplier_limit r
  have B : Tendsto m atTop (𝓝 1) := by
    have L := (A.mul P.eps_limit).add_const 1
    rw [mul_zero,zero_add] at L
    exact L.congr fun n => by rw [div_mul_cancel₀ _ (P.eps n).ne',sub_add_cancel]
  have L := (B.const_mul a).sub (A.div P.ratio two_ne_zero)
  rw [mul_one] at L
  refine L.congr fun n => ?_
  change a * m n - ((m n-1)/P.ε n)/(P.s n/P.ε n) = (1-(1-a*P.s n)*m n)/P.s n
  have h := P.eps n
  have j := P.spos n
  field_simp
  ring

lemma gap {c r a δ : ℝ} (u : δ < a-(1+max 0 (r*(x-1)))/2)
    (H : ∀ᶠ n in atTop, (P.b n).inputs.real (Iic c) ≤ 1-a*P.s n) :
    ∀ᶠ n in atTop, (P.b n).inputs.real (Iic c)*(P.b n).multiplier (P.b n).q r ≤ 1-δ*P.s n := by
  filter_upwards [H,(P.gap_limit a r).eventually (lt_mem_nhds u)] with n h k
  refine (mul_le_mul_of_nonneg_right h (P.b n).multi_nn).trans ?_
  linarith only [(lt_div_iff₀ (P.spos n)).mp k]

end SparseLaw.Slope.Survival.Critical
