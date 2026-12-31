module

public import SparseLaw.Slope.ShortLoadLimit
public import SparseLaw.Slope.CriticalInverse

@[expose] public section


/-! # Convergence of the signed responses in value -/
open MeasureTheory Set Filter Topology Real
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace SparseLaw.Slope.LogInsert
open Slightly Survival

namespace Skipped

private lemma norm_scale {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (a : ℝ) (x : X) :
    ‖a • x‖ = ‖a‖*‖x‖ := norm_smul a x

private lemma small {M : ℝ} {f : C1} (p : 0 < M) (h : ‖f‖ ≤ M) : ‖M⁻¹ • f‖ ≤ 1 := by
  rw [norm_scale (X := C1),Real.norm_of_nonneg (inv_pos.mpr p).le,inv_mul_le_iff₀ p,mul_one]
  exact h

private lemma residual {P Q : Skipped} {M e : ℝ} {f k : C1} (p : 1 ≤ M) (v : ‖f‖ ≤ M)
    (h : Q.Perturb P e) (a : Q.branch.system 1 f = Q.forcing)
    (b : P.branch.system 1 k = P.forcing) :
    ‖(P.branch.system 1 (M⁻¹ • (f-k))).val‖ ≤ 180*e := by
  have m := zero_lt_one.trans_le p
  apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
  intro u
  have d := h.compare (Cubic.bounded_unit (small m v)) false u
  rw [observe_L,observe_L] at d
  change |(Q.branch.operator (M⁻¹ • f)).val u -
    (P.branch.operator (M⁻¹ • f)).val u| ≤ _ at d
  rw [map_smul,map_smul] at d
  change |M⁻¹*Q.branch.L f.val u - M⁻¹*P.branch.L f.val u| ≤ _ at d
  have j : |M⁻¹*(Q.forcing.val u-P.forcing.val u)| ≤ 66*e := by
    rw [abs_mul,abs_of_pos (inv_pos.mpr m)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ p)).trans
      (((Q.forcing.val-P.forcing.val).norm_coe_le_norm u).trans h.forcing)
  have i : (Q.branch.system 1 f).val u = Q.forcing.val u := by rw [a]
  rw [Branch.system_val,one_mul] at i
  have s : P.branch.system 1 (f-k) = P.branch.system 1 f - P.branch.system 1 k := by
    have sub {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (T : X →L[ℝ] X)
        (x y : X) : T (x-y) = T x-T y := map_sub _ _ _
    exact sub (X := C1) _ _ _
  rw [map_smul,s,b]
  change |M⁻¹*((P.branch.system 1 f).val u - P.forcing.val u)| ≤ _
  rw [Branch.system_val,one_mul,show M⁻¹*(f.val u-P.branch.L f.val u-P.forcing.val u) =
    M⁻¹*(Q.forcing.val u-P.forcing.val u)+(M⁻¹*Q.branch.L f.val u-M⁻¹*P.branch.L f.val u) by
      rw [← i]; ring]
  exact (abs_add_le _ _).trans ((add_le_add j d).trans_eq (by ring))

theorem values {P : Skipped} (D : P.branch.Drift) (T : P.branch.Trivial)
    (Q : ℕ → Skipped) (H : ∀ e > 0, ∀ᶠ i in atTop, (Q i).Perturb P e)
    {k : C1} (b : P.branch.system 1 k = P.forcing) (f : ℕ → C1)
    (a : ∀ n, (Q n).branch.system 1 (f n) = (Q n).forcing)
    (l : ∃ C > (0:ℝ), ∀ᶠ n in atTop, (Q n).branch.Controlled C) :
    Tendsto (fun n => (f n).val) atTop (𝓝 k.val) := by
  obtain ⟨C,p,c⟩ := l
  let M := 1 + C*10 + ‖k‖
  have h : 1 ≤ M := by unfold M; linarith [norm_nonneg k]
  have m := zero_lt_one.trans_le h
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  obtain ⟨δ,j,B⟩ := P.branch.modulus D T (div_pos e m)
  filter_upwards [c,H 1 one_pos,H (δ/180) (by positivity)] with n w v u
  have i := (w 1 ⟨zero_le_one,le_rfl⟩).2 (f n)
  rw [a] at i
  have q := v.mass le_rfl
  change ((Q n).both univ).toReal ≤ 5 at q
  rw [both,add_apply,Measure.map_apply (mt _) MeasurableSet.univ,
    Measure.map_apply (mt _) MeasurableSet.univ,preimage_univ,preimage_univ,
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at q
  have l : ‖(Q n).forcing‖ ≤ 10 := by
    apply (Q n).forcing_bound.trans
    unfold Measure.real
    linarith
  have o := i.trans (mul_le_mul_of_nonneg_left l p.le)
  have v' : ‖f n‖ + ‖k‖ ≤ M := by unfold M; linarith
  have s := small m ((norm_sub_le (f n) k).trans v')
  have z := B 1 ⟨zero_le_one,le_rfl⟩ _ s ((residual h ((le_add_of_nonneg_right
    (norm_nonneg k)).trans v') u (a n) b).trans (by linarith))
  rw [dist_eq_norm]
  change ‖M⁻¹ • ((f n).val-k.val)‖ < ε/M at z
  rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr m).le,← div_eq_inv_mul] at z
  exact (div_lt_div_iff_of_pos_right m).mp z

end Skipped
end SparseLaw.Slope.LogInsert
