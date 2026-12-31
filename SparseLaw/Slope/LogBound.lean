module

public import SparseLaw.Slope.LogOperator
public import SparseLaw.Slope.Continuation
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # A priori estimates on the bounded C¹ space

The value estimate loses only the norm on a fixed compact interval.
The derivative estimate has a strict loss everywhere.
-/
open MeasureTheory Filter Topology Real Set
open scoped NNReal BoundedContinuousFunction
noncomputable section
namespace SparseLaw.Slope.LogInsert
namespace Probe
variable {base : Base} (b : Probe base) {t γ : ℝ}

def along {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (T : X →L[ℝ] X) (γ : ℝ) :=
  ContinuousLinearMap.id ℝ X - γ • T

def system (γ : ℝ) : C1 →L[ℝ] C1 := along (X := C1) b.operator γ

lemma weighted (f : Test) {w : ℝ → ℝ} {l u δ A : ℝ}
    (lp : 0 < l) (dp : 0 < δ) (lo : ∀ t > 0, l ≤ w t) (hi : ∀ t > 0, w t ≤ u)
    (ineq : ∀ R ≥ 0, (∀ t > 0, |f (log t)| ≤ R*w t) →
      ∀ t > 0, |f (log t)| ≤ A + R*(w t - δ)) : ‖f‖ ≤ A/δ*u := by
  let r := fun t => |f (log t)|/w t
  let S := r '' Ioi 0
  let R := sSup S
  have hp t (h : 0 < t) := lp.trans_le (lo t h)
  have bound : BddAbove S := by
    refine ⟨‖f‖/l,?_⟩
    rintro _ ⟨t,h,rfl⟩
    exact div_le_div₀ (norm_nonneg _) (show |f (log t)| ≤ ‖f‖ from f.norm_coe_le_norm _) lp (lo t h)
  have le t (h : 0 < t) : |f (log t)| ≤ R*w t :=
    (div_le_iff₀ (hp _ h)).mp (le_csSup bound ⟨t,h,rfl⟩)
  have rp : 0 ≤ R := (show 0 ≤ r 1 from div_nonneg (abs_nonneg _) (hp _ one_pos).le).trans
    (le_csSup bound ⟨1,show (1:ℝ) ∈ Ioi 0 from (zero_lt_one : (0:ℝ) < 1),rfl⟩)
  have up : 0 < u := (hp _ one_pos).trans_le (hi _ one_pos)
  have e : R ≤ A/δ := by
    rw [le_div_iff₀ dp]
    by_contra! fail
    let v := (R*δ-A)/u
    have vp : 0 < v := div_pos (sub_pos.mpr fail) up
    apply (sub_lt_self R vp).not_ge
    refine csSup_le ⟨r 1,1,show (1:ℝ) ∈ Ioi 0 from (zero_lt_one : (0:ℝ) < 1),rfl⟩ ?_
    rintro _ ⟨t,(h : 0 < t),rfl⟩
    change r t ≤ _
    unfold r
    rw [div_le_iff₀ (hp _ h)]
    have eq : v*u = R*δ-A := div_mul_cancel₀ _ up.ne'
    linarith only [ineq R rp le t h,mul_le_mul_of_nonneg_left (hi t h) vp.le,eq]
  apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
  intro x
  have h := le _ (exp_pos x)
  rw [log_exp] at h
  exact h.trans (mul_le_mul e (hi _ (exp_pos x)) (hp _ (exp_pos x)).le (rp.trans e))

def KW (M t : ℝ) := (b.d:ℝ) * ∫ z, kernelW b.d b.q M t z.1 z.2 ∂b.pair
def J (t : ℝ) (z : ℝ × ℝ) :=
  b.d*same b.d b.q 1 z.1 z.2 t ^ 2 * (base.h (b.plus t z).1).toReal +
  b.d*cross b.d b.q 1 z.1 z.2 t ^ 2 * (base.h (b.minus t z).1).toReal

lemma k_meas (M t : ℝ) : Measurable (fun z : ℝ × ℝ => kernelW b.d b.q M t z.1 z.2) := by
  unfold kernelW W same cross A B Q V
  fun_prop

lemma k_bound {M t : ℝ} (hm : 0 ≤ M) (ht : 0 < t) :
    ∀ᵐ z ∂b.pair, ‖kernelW b.d b.q M t z.1 z.2‖ ≤ 1+M := by
  filter_upwards [b.nn] with z hz
  have k := kernelW_bounds b.dp b.hq hz.1 hz.2 ht hm
  exact (Real.norm_of_nonneg k.1).trans_le k.2

lemma J_meas (t : ℝ) : Measurable (b.J t) := by
  unfold J
  exact ((show Measurable (fun z : ℝ × ℝ => b.d*same b.d b.q 1 z.1 z.2 t ^ 2) by
    unfold same Q V; fun_prop).mul (base.hm.comp (b.mp t).fst).ennreal_toReal).add
      ((show Measurable (fun z : ℝ × ℝ => b.d*cross b.d b.q 1 z.1 z.2 t ^ 2) by
        unfold cross Q V; fun_prop).mul (base.hm.comp (b.mm t).fst).ennreal_toReal)

lemma J_range_at (ht : 0 < t) (z : ℝ × ℝ) (hz : 0 ≤ z.1 ∧ 0 ≤ z.2) : b.J t z ∈ Icc (0:ℝ) ((b.d:ℝ)^2) := by
  have hd := b.dp
  have hq := b.hq
  obtain ⟨i,j⟩ := hz
  have a := base.h_le (show 0 ≤ (b.plus t z).1 by unfold plus A Q V; dsimp; positivity)
  have v := base.h_le (show 0 ≤ (b.minus t z).1 by unfold minus B Q V; dsimp; positivity)
  obtain ⟨c,r,e,w⟩ := weights hd hq zero_le_one i j ht
  unfold J
  refine ⟨by positivity,?_⟩
  refine (add_le_add (mul_le_mul_of_nonneg_left a (by positivity))
    (mul_le_mul_of_nonneg_left v (by positivity))).trans ?_
  have l : same b.d b.q 1 z.1 z.2 t ^ 2 + cross b.d b.q 1 z.1 z.2 t ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg c.le r]
  linarith only [mul_le_mul_of_nonneg_left l (sq_nonneg (b.d:ℝ))]

lemma J_range (ht : 0 < t) : ∀ᵐ z ∂b.pair, b.J t z ∈ Icc (0:ℝ) ((b.d:ℝ)^2) :=
  b.nn.mono (b.J_range_at ht)

lemma J_int (ht : 0 < t) : Integrable (b.J t) b.pair :=
  .of_bound (b.J_meas t).aestronglyMeasurable _ ((b.J_range ht).mono fun _ h =>
    (Real.norm_of_nonneg h.1).trans_le h.2)

private lemma dx_est (f : C1) {M e R : ℝ} (m : 0 ≤ M) (p : 0 < e) (r : 0 ≤ R)
    (w : ∀ t > 0, |f.slope (log t)| ≤ R*((base.h t).toReal + e*W M t))
    (ht : 0 < t) :
    |(b.operator f).slope (log t)| ≤ b.d*‖f.val‖ +
      R*((∫ z, b.J t z ∂b.pair) + e*b.KW M t) := by
  have j : Integrable (fun z => kernelW b.d b.q M t z.1 z.2) b.pair :=
    .of_bound (b.k_meas M t).aestronglyMeasurable _ (b.k_bound m ht)
  have i : Integrable (fun z => b.J t z + e*(b.d*kernelW b.d b.q M t z.1 z.2)) b.pair :=
    (b.J_int ht).add ((j.const_mul _).const_mul _)
  rw [operator_slope,exp_log ht,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae (b.int_dx f ht).norm
    ((integrable_const (b.d*‖f.val‖)).add (i.const_mul R)) ?_).trans_eq ?_)
  · filter_upwards [b.nn] with z hz
    refine (b.dx_bound f ht hz).trans ?_
    obtain ⟨l,k,L⟩ := b.weight ht hz
    obtain ⟨a,v⟩ := hz
    have hd := b.dp
    have hq := b.hq
    have branch {x y : ℝ} (c : y ∈ Icc (0:ℝ) 1) (bnd : 0 < x ∨ y = 0) :
        b.d*y^2*|f.slope (log x)| ≤ R*(b.d*y^2*(base.h x).toReal + e*(b.d*y*W M x)) := by
      rcases bnd with g|g
      · have Y := mul_le_mul_of_nonneg_left (w x g) (mul_nonneg hd.le (sq_nonneg y))
        have U := zero_le_one.trans (W_bounds m g.le).1
        have Z := mul_le_mul_of_nonneg_left (pow_le_of_le_one c.1 c.2 (by decide : 2 ≠ 0))
          (show 0 ≤ R*e*b.d*W M x by positivity)
        linarith only [Y,Z]
      · simp [g]
    have i1 := branch (y := b.c t z) (x := (b.plus t z).1) ⟨l,by linarith⟩
      (.inl (by unfold plus A Q V; dsimp; positivity))
    have i2 := branch (y := b.r t z) (x := (b.minus t z).1) ⟨k,by linarith⟩ (by
      rcases v.eq_or_lt with eq|g
      · exact .inr (by simp [Probe.r,cross,← eq])
      exact .inl (by unfold minus B Q V; dsimp; positivity))
    simp only [Pi.add_apply,x,y,J,kernelW,Probe.r,c,plus,minus] at i1 i2 ⊢
    linarith only [i1,i2]
  · simp only [Pi.add_apply]
    rw [integral_add (integrable_const _) (i.const_mul _),integral_const_mul,integral_const,
      probReal_univ,one_smul]
    have j' : Integrable (fun z => e*(b.d*kernelW b.d b.q M t z.1 z.2)) b.pair :=
      (j.const_mul _).const_mul _
    rw [integral_const_mul,integral_add (b.J_int ht) j',integral_const_mul,integral_const_mul,KW]

lemma system_val (f : C1) (γ u : ℝ) :
    (b.system γ f).val u = f.val u - γ*(b.operator f).val u := rfl

lemma system_slope (f : C1) (γ u : ℝ) :
    (b.system γ f).slope u = f.slope u - γ*(b.operator f).slope u := rfl

lemma err_value (f : C1) (hg : γ ∈ Icc (0:ℝ) 1) (u : ℝ) :
    |f.val u| ≤ ‖(b.system γ f).val‖ + |(b.operator f).val u| := by
  have h : |(b.system γ f).val u| ≤ ‖(b.system γ f).val‖ :=
    (b.system γ f).val.norm_coe_le_norm _
  rw [system_val] at h
  have i := abs_sub_le (f.val u) (γ*(b.operator f).val u) 0
  rw [sub_zero,sub_zero,abs_mul,abs_of_nonneg hg.1] at i
  exact i.trans (add_le_add h (mul_le_of_le_one_left (abs_nonneg _) hg.2))

lemma err_slope (f : C1) (hg : γ ∈ Icc (0:ℝ) 1) (u : ℝ) :
    |f.slope u| ≤ ‖b.system γ f‖ + |(b.operator f).slope u| := by
  have h : |(b.system γ f).slope u| ≤ ‖b.system γ f‖ :=
    ((b.system γ f).slope.norm_coe_le_norm _).trans (b.system γ f).slope_le
  rw [system_slope] at h
  have i := abs_sub_le (f.slope u) (γ*(b.operator f).slope u) 0
  rw [sub_zero,sub_zero,abs_mul,abs_of_nonneg hg.1] at i
  exact i.trans (add_le_add h (mul_le_of_le_one_left (abs_nonneg _) hg.2))

theorem slope_estimate {M e δ : ℝ} (m : 0 < M) (p : 0 < e) (dp : 0 < δ)
    (H : ∀ t > 0, (∫ z, b.J t z ∂b.pair) + e*b.KW M t + δ ≤ (base.h t).toReal + e*W M t)
    (γ : ℝ) (hg : γ ∈ Icc (0:ℝ) 1) (f : C1) :
    ‖f.slope‖ ≤ (‖b.system γ f‖ + b.d*‖f.val‖)*((b.d+e*(1+M))/δ) := by
  rw [← mul_div_assoc,← div_mul_eq_mul_div]
  refine weighted f.slope (w := fun t => (base.h t).toReal+e*W M t) p dp
    (fun t ht => le_add_of_nonneg_of_le ENNReal.toReal_nonneg
      (le_mul_of_one_le_right p.le (W_bounds m.le ht.le).1))
    (fun t ht => add_le_add (base.h_le ht.le) (mul_le_mul_of_nonneg_left (W_bounds m.le ht.le).2 p.le)) ?_
  intro R r g t ht
  have j := b.dx_est f m.le p r g ht
  linarith only [j,b.err_slope f hg (log t),mul_le_mul_of_nonneg_left (H t ht) r]

private lemma op_est (f : C1) {M R : ℝ} (m : 0 ≤ M) (_hr : 0 ≤ R)
    (w : ∀ t > 0, |f.val (log t)| ≤ R*W M t) (ht : 0 < t) :
    |(b.operator f).val (log t)| ≤ R*b.KW M t := by
  have j : Integrable (fun z => kernelW b.d b.q M t z.1 z.2) b.pair :=
    .of_bound (b.k_meas M t).aestronglyMeasurable _ (b.k_bound m ht)
  rw [operator_val,exp_log ht,b.L_eq,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae (b.int_test f.val ht).norm
    ((j.const_mul (b.d:ℝ)).const_mul R) ?_).trans_eq ?_)
  · filter_upwards [b.nn] with z hz
    obtain ⟨l,k,_⟩ := b.weight ht hz
    obtain ⟨a,v⟩ := hz
    have hd := b.dp
    have hq := b.hq
    change ‖b.test f.val t z‖ ≤ R*(b.d*kernelW b.d b.q M t z.1 z.2)
    rw [Real.norm_eq_abs,test,abs_mul,abs_of_pos hd]
    have a1 := mul_le_mul_of_nonneg_left
      (w (b.plus t z).1 (by unfold plus A Q V; dsimp; positivity)) l
    have b1 : b.r t z * |f.val (b.y t z)| ≤ b.r t z * (R*W M (b.minus t z).1) := by
      rcases v.eq_or_lt with e|p
      · simp [Probe.r,cross,← e]
      exact mul_le_mul_of_nonneg_left (w _ (by unfold minus B Q V; dsimp; positivity)) k
    rw [mul_left_comm R (b.d:ℝ)]
    apply mul_le_mul_of_nonneg_left _ hd.le
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg l,abs_of_nonneg k]
    refine (add_le_add a1 b1).trans_eq ?_
    unfold kernelW c Probe.r plus minus
    dsimp
    ring
  · rw [integral_const_mul,integral_const_mul,KW]

theorem value_estimate {M θ l u : ℝ} (m : 0 < M) (hθ : θ ∈ Ico (0:ℝ) 1)
    (F : ∀ t > 0, t ∉ Icc l u → b.KW M t ≤ θ*W M t)
    (γ : ℝ) (hg : γ ∈ Icc (0:ℝ) 1) (f : C1)
    (ε : ℝ) (ep : 0 ≤ ε) (g : ∀ x ∈ log '' Icc l u, |f.val x| ≤ ε) :
    ‖f.val‖ ≤ (‖(b.system γ f).val‖ + ε)*((1+M)/(1-θ)) := by
  rw [← mul_div_assoc,← div_mul_eq_mul_div]
  refine weighted f.val (w := W M) zero_lt_one (sub_pos.mpr hθ.2)
    (fun _ h => (W_bounds m.le h.le).1) (fun _ h => (W_bounds m.le h.le).2) ?_
  intro R r w t ht
  have j := (W_bounds m.le ht.le).1
  by_cases a : t ∈ Icc l u
  · exact (g _ ⟨t,a,rfl⟩).trans (le_add_of_le_of_nonneg (le_add_of_nonneg_left (norm_nonneg (b.system γ f).val))
      (mul_nonneg r (sub_nonneg.mpr (by linarith [hθ.1]))))
  · have p : b.KW M t ≤ W M t - (1-θ) := by
      linarith only [F t ht a,mul_le_mul_of_nonneg_left j (sub_pos.mpr hθ.2).le]
    exact (b.err_value f hg _).trans (add_le_add (le_add_of_nonneg_right ep)
      ((b.op_est f m.le r w ht).trans (mul_le_mul_of_nonneg_left p r)))

end Probe
end SparseLaw.Slope.LogInsert
