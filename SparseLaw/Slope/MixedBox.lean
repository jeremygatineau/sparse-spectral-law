module

public import SparseLaw.Slope.MixedRadial

@[expose] public section


/-! # Rectangular derivative budgets for two marked positions

The horizontal order counts derivatives in the first variable. Each
horizontal derivative retains the same vertical test budget. -/
open MeasureTheory Set Real Filter Topology
noncomputable section
namespace SparseLaw.Slope.LogInsert.Weak

abbrev Kernel := ℝ → ℝ → ℝ

def Box (j : ℕ) (M : ℝ) : ℕ → Kernel → Prop
  | 0, f => (∀ x, SmoothBound j (f x) M) ∧ ∀ y, Continuous (fun x => f x y)
  | i+1, f => (∀ x, SmoothBound j (f x) M) ∧
    ∃ g : Kernel, (∀ x y, HasDerivAt (fun u => f u y) (g x y) x) ∧ Box j M i g

namespace Box
variable {i j : ℕ} {M N : ℝ} {f g : Kernel}

lemma slice (h : Box j M i f) (x : ℝ) : SmoothBound j (f x) M := by
  cases i <;> rw [Box] at h <;> exact h.1 x

lemma cont (h : Box j M i f) (y : ℝ) : Continuous (fun x => f x y) := by
  cases i with
  | zero => rw [Box] at h; exact h.2 y
  | succ i =>
    rw [Box] at h
    obtain ⟨g,d,_⟩ := h.2
    exact continuous_iff_continuousAt.mpr fun x => (d x y).continuousAt

lemma nn (h : Box j M i f) : 0 ≤ M := (h.slice 0).nn

lemma mono (h : Box j M i f) (p : M ≤ N) : Box j N i f := by
  induction i generalizing f with
  | zero => rw [Box]; exact ⟨fun x => (h.slice x).mono p,h.cont⟩
  | succ i ih =>
    rw [Box] at h ⊢
    obtain ⟨b,g,d,l⟩ := h
    exact ⟨fun x => (b x).mono p,g,d,ih l⟩

lemma lower (h : Box j M (i+1) f) : Box j M i f := by
  induction i generalizing f with
  | zero => rw [Box]; exact ⟨h.slice,h.cont⟩
  | succ i ih =>
    rw [Box] at h ⊢
    obtain ⟨b,g,d,l⟩ := h
    exact ⟨b,g,d,ih l⟩

lemma add (h : Box j M i f) (l : Box j N i g) :
    Box j (M+N) i (fun x y => f x y + g x y) := by
  induction i generalizing f g with
  | zero =>
    rw [Box]
    exact ⟨fun x => (h.slice x).add (l.slice x),fun y => (h.cont y).add (l.cont y)⟩
  | succ i ih =>
    rw [Box] at h l ⊢
    obtain ⟨a,u,d,b⟩ := h
    obtain ⟨c,v,e,r⟩ := l
    exact ⟨fun x => (a x).add (c x),_,fun x y => (d x y).add (e x y),ih b r⟩

lemma scale (h : Box j M i f) (a : ℝ) :
    Box j (|a| * M) i (fun x y => a*f x y) := by
  induction i generalizing f with
  | zero =>
    rw [Box]
    exact ⟨fun x => (h.slice x).scale a,fun y => continuous_const.mul (h.cont y)⟩
  | succ i ih =>
    rw [Box] at h ⊢
    obtain ⟨b,g,d,l⟩ := h
    exact ⟨fun x => (b x).scale a,_,fun x y => (d x y).const_mul a,ih l⟩

lemma mul (h : Box j M i f) (l : Box j N i g) :
    Box j (2^(i+j)*M*N) i (fun x y => f x y * g x y) := by
  induction i generalizing f g with
  | zero =>
    rw [Box,zero_add]
    exact ⟨fun x => (h.slice x).mul (l.slice x),fun y => (h.cont y).mul (l.cont y)⟩
  | succ i ih =>
    have a := h.lower
    have b := l.lower
    have p := h.nn
    have q := l.nn
    rw [Box] at h l ⊢
    obtain ⟨c,u,d,r⟩ := h
    obtain ⟨e,v,t,s⟩ := l
    refine ⟨fun x => ((c x).mul (e x)).mono ?_,_,fun x y => (d x y).mul (t x y),
      ((ih r b).add (ih a s)).mono ?_⟩
    · gcongr
      · norm_num
      · omega
    rw [show i+1+j=i+j+1 by omega,pow_succ]
    exact le_of_eq (by ring)

def cost (j : ℕ) (N : ℝ) : ℕ → ℝ
  | 0 => SmoothBound.compCost N j
  | i+1 => SmoothBound.compCost N j + 2^(i+j) * cost j N i * N

lemma cost_nn (j i : ℕ) (p : 0 ≤ N) : 0 ≤ cost j N i := by
  have c := SmoothBound.comp_nonneg p j
  induction i with
  | zero => exact c
  | succ i ih => rw [cost]; positivity

lemma compose {F : ℝ → ℝ} {u v : Kernel}
    (a : ∀ x y, HasDerivAt (fun z => f z y) (u x y) x)
    (b : ∀ x y, HasDerivAt (f x) (v x y) y)
    (c : Box j N i u) (d : ∀ x, SmoothBound j (v x) N)
    (s : SmoothBound (j+i) F M) :
    Box j (cost j N i * M) i (fun x y => F (f x y)) := by
  induction i generalizing F with
  | zero =>
    rw [Box]
    exact ⟨fun x => s.compose (b x) (d x),fun y => s.smooth.continuous.comp
      (continuous_iff_continuousAt.mpr fun x => (a x y).continuousAt)⟩
  | succ i ih =>
    have p := c.nn
    have q := s.nn
    have z := cost_nn j i p
    have B := SmoothBound.comp_nonneg p j
    rw [Box]
    refine ⟨fun x => ((s.restrict (show j ≤ j+(i+1) by omega)).compose (b x) (d x)).mono ?_,
      _,fun x y => (s.diff _).comp x (a x y),((ih c.lower s.prime).mul c.lower).mono ?_⟩
    · rw [cost]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) q
    rw [cost,add_mul]
    exact (le_of_eq (by ring : 2^(i+j) * (cost j N i*M) * N =
      2^(i+j) * cost j N i * N * M)).trans (le_add_of_nonneg_left (by positivity))

end Box
end SparseLaw.Slope.LogInsert.Weak

end

/-! # Successive signed integrations for linearly growing kernels

A bound on the mixed first derivative and its rectangular derivatives
suffices. The original kernel need not be bounded. The pure first
derivative is used only for differentiation under the integral. -/
open MeasureTheory Set Real Filter Topology
noncomputable section
namespace SparseLaw.Slope.LogInsert.Weak.LogPair

variable (P : LogPair) {n k : ℕ} {M : ℝ}

def applyDiff (f : ℝ → ℝ) := (∫ y, f y ∂P.ν) - ∫ y, f y ∂P.μ

lemma primitive {f g : ℝ → ℝ} (d : ∀ x, HasDerivAt f (g x) x)
    (h : SmoothBound (n+1) g M) :
    Integrable f P.μ ∧ Integrable f P.ν ∧
      |P.applyDiff f| ≤ M * ‖P.delta n‖ := by
  have e (x : ℝ) : anti h.toC1.val x = f x - f 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => d u)
      (h.smooth.continuous.intervalIntegrable _ _)
  have i (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (r : Integrable (fun x => x) ρ) :
      Integrable f ρ := by
    have a : Integrable (anti h.toC1.val) ρ :=
      (r.abs.const_mul ‖h.toC1.val‖).mono' (anti_cont _).aestronglyMeasurable
        (.of_forall (Segment.anti_le _))
    exact (a.add (integrable_const (f 0))).congr (.of_forall fun x => by
      change anti h.toC1.val x + f 0 = f x
      rw [e,sub_add_cancel])
  have a := i _ P.first
  have b := i _ P.second
  refine ⟨a,b,?_⟩
  apply le_of_forall_pos_le_add
  intro ε p
  let K := M + ε / (‖P.delta n‖+1)
  have q : 0 < K := add_pos_of_nonneg_of_pos h.nn (by positivity)
  have z := h.mono (show M ≤ K from le_add_of_nonneg_right (by positivity))
  let t := scale q (k := h.toC1) z
  have r (u : ℝ) : K * anti t.k.val u = f u - f 0 :=
    (unscale q (k := h.toC1) z u).trans (e u)
  have w : K * eval t (P.delta n) = P.applyDiff f := by
    simp only [delta,applyDiff,map_sub,centred P.first,centred P.second,mul_sub,
      ← integral_const_mul,r,integral_sub a (integrable_const _),
      integral_sub b (integrable_const _),integral_const,probReal_univ,one_smul]
    ring
  rw [← w,abs_mul,abs_of_pos q]
  refine (mul_le_mul_of_nonneg_left (eval_norm t _) q.le).trans ?_
  unfold K
  rw [add_mul]
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
    (show 0 ≤ ε / (‖P.delta n‖+1) by positivity)).trans_eq (div_mul_cancel₀ _ (by positivity)))

lemma integral_deriv {f g : Kernel} {C : ℝ}
    (m : ∀ x, Continuous (f x)) (l : ∀ x, Continuous (g x))
    (b : ∀ x y, |g x y| ≤ C) (d : ∀ x y, HasDerivAt (fun u => f u y) (g x y) x)
    (x : ℝ) (a : Integrable (f x) P.μ) (c : Integrable (f x) P.ν) :
    HasDerivAt (fun u => P.applyDiff (f u)) (P.applyDiff (g x)) x := by
  have e (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (i : Integrable (f x) ρ) :
      HasDerivAt (fun u => ∫ y, f u y ∂ρ) (∫ y, g x y ∂ρ) x :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := f) (F' := g)
      (bound := fun _ => C) (s := univ) univ_mem
      (.of_forall fun u => (m u).aestronglyMeasurable) i (l x).aestronglyMeasurable
      (.of_forall fun y u _ => b u y) (integrable_const _)
      (.of_forall fun y u _ => d u y)).2
  exact (e _ c).sub (e _ a)

lemma box_insert {f : Kernel} (h : Box (n+2) M k f) :
    SmoothBound k (fun x => P.applyDiff (f x)) (M * ‖P.delta n‖) := by
  induction k generalizing f with
  | zero =>
    have c (ρ : Measure ℝ) [IsProbabilityMeasure ρ] : Continuous (fun x => ∫ y, f x y ∂ρ) := by
      refine continuous_iff_continuousAt.mpr fun x => ?_
      exact tendsto_integral_filter_of_dominated_convergence (fun _ => M)
        (.of_forall fun u => (h.slice u).smooth.continuous.aestronglyMeasurable)
        (.of_forall fun u => .of_forall (h.slice u).val) (integrable_const _)
        (.of_forall fun y => (h.cont y).continuousAt.tendsto)
    exact SmoothBound.zero ((c P.ν).sub (c P.μ)) (fun x => P.test (h.slice x))
  | succ k ih =>
    rw [Box] at h
    obtain ⟨a,g,d,l⟩ := h
    exact SmoothBound.step (fun x => P.test (a x))
      (fun x => P.integral_deriv (fun u => (a u).smooth.continuous)
        (fun u => (l.slice u).smooth.continuous) (fun u => (l.slice u).val) d x
        (.of_bound (a x).smooth.continuous.aestronglyMeasurable M (.of_forall (a x).val))
        (.of_bound (a x).smooth.continuous.aestronglyMeasurable M (.of_forall (a x).val))) (ih l)

theorem mixed (Q : LogPair) {f g : Kernel} {C : ℝ}
    (a : ∀ x, Integrable (f x) P.μ) (c : ∀ x, Integrable (f x) P.ν)
    (m : ∀ x, Continuous (f x)) (b : ∀ x y, |g x y| ≤ C)
    (d : ∀ x y, HasDerivAt (fun u => f u y) (g x y) x)
    (h : Box (n+2) M (k+1) g) :
    |Q.applyDiff (fun x => P.applyDiff (f x))| ≤
      M * ‖P.delta n‖ * ‖Q.delta k‖ :=
  (Q.primitive (fun x => P.integral_deriv m (fun u => (h.slice u).smooth.continuous)
    b d x (a x) (c x)) (P.box_insert h)).2.2

end SparseLaw.Slope.LogInsert.Weak.LogPair

end
