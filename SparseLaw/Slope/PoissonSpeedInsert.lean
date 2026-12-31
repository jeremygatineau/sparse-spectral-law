module

public import SparseLaw.Slope.PoissonPrimitiveBound

@[expose] public section


/-! # Speed first, then arbitrary signed positions on the fixed lists -/
open MeasureTheory Real Filter Topology
noncomputable section
namespace SparseLaw.Slope.LogInsert.Inward
open Chart Weak
variable {I : Type} [DecidableEq I] {d B q y M : ℝ} {F G : State I → ℝ} {n k : ℕ}

def interior (d B q y : ℝ) := max |(d-1)/B| q < price (d-1) y

lemma inside (a : interior d B q y) (x : I → ℝ) : (window I d B q).valid (y,x) :=
  ⟨⟨(abs_nonneg _).trans_lt (max_lt_iff.mp a).1,(max_lt_iff.mp a).1.le⟩,(max_lt_iff.mp a).2.le⟩

lemma speed_deriv (b : 0 < B) (a : interior d B q y)
    (t : (window I d B q).Partial none F G) (x : I → ℝ) :
    HasDerivAt (fun u => F (u,x)) (B*G (y,x)) y := by
  let T := fun u => (u-y)*B
  have m : HasDerivAt T B y := by simpa [T] using ((hasDerivAt_id' y).sub_const y).mul_const B
  have e := (t _ (inside a x)).comp_of_eq y m (by simp [T])
  rw [mul_comm] at e
  refine e.congr_of_eventuallyEq (.of_forall fun u => ?_)
  simp [T,window,cut,chart,mul_div_cancel_right₀ _ b.ne']

theorem speed_slice (b : 0 < B) (a : interior d B q y)
    (h : (window I d B q).Bound (k+n) M F) :
    (marks I).Bound n (B^k*M) (fun x => iteratedDeriv k (fun u => F (u,x)) y) := by
  induction k generalizing F M y with
  | zero =>
    simp only [zero_add] at h
    simp only [pow_zero,one_mul,iteratedDeriv_zero]
    exact freeze (inside a) h
  | succ k ih =>
    rw [Nat.succ_add] at h
    unfold Bound at h
    rw [Jet] at h
    obtain ⟨G,t,v⟩ := h.2 none
    have g := v.scale B
    rw [abs_of_pos b] at g
    have r := ih a g
    have c : Continuous (price (d-1)) := by unfold price; fun_prop
    have e (x : I → ℝ) :
        iteratedDeriv (k+1) (fun u => F (u,x)) y =
          iteratedDeriv k (fun u => B*G (u,x)) y := by
      rw [iteratedDeriv_succ']
      exact Filter.EventuallyEq.iteratedDeriv_eq k
        ((c.continuousAt.eventually (lt_mem_nhds a)).mono fun _ z => (speed_deriv b z t x).deriv)
    simp_rw [e,pow_succ,mul_assoc]
    exact r

theorem mixed_insert (b : 0 < B) (a : interior d B q y)
    (h : (window I d B q).First n M F) (ps : List (Position I))
    (z : 1 ≤ k+ranks ps) (l : k+ranks ps ≤ n+1) (x : I → ℝ) :
    |insertAll ps (fun v => iteratedDeriv k (fun u => F (u,v)) y) x| ≤
      B^k*M*norms ps := by
  cases k with
  | zero =>
    simp only [zero_add] at z l
    simp only [iteratedDeriv_zero,pow_zero,one_mul]
    apply primitive_bound ps (by rintro rfl; simp [ranks] at z) l
    intro i
    obtain ⟨g,t,w⟩ := h (some i)
    exact ⟨_,fun v _ => t _ (inside a v),freeze (inside a) w⟩
  | succ k =>
    obtain ⟨g,t,w⟩ := h none
    have e : n = k+(n-k) := by omega
    rw [e] at w
    have v := w.scale B
    rw [abs_of_pos b] at v
    have r := speed_slice b a v
    have c : Continuous (price (d-1)) := by unfold price; fun_prop
    have j (x : I → ℝ) :
        iteratedDeriv (k+1) (fun u => F (u,x)) y =
          iteratedDeriv k (fun u => B*g (u,x)) y := by
      rw [iteratedDeriv_succ']
      exact Filter.EventuallyEq.iteratedDeriv_eq k
        ((c.continuousAt.eventually (lt_mem_nhds a)).mono fun _ z => (speed_deriv b z t x).deriv)
    simp_rw [j,pow_succ,mul_assoc]
    have s : n-k = ranks ps+(n-k-ranks ps) := by omega
    rw [s] at r
    exact ((insert_bound ps r).val x trivial).trans_eq (by unfold norms; ring)

end SparseLaw.Slope.LogInsert.Inward
