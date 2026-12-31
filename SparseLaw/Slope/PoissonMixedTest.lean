module

public import SparseLaw.Slope.PoissonRatios

@[expose] public section


/-! # The primitive test after every marked insertion and the actual length -/
open Real
noncomputable section
namespace SparseLaw.Slope.LogInsert.Inward
open Chart Length

def Chart.cut {X J : Type} (D : Chart X J) (a : X → Prop) : Chart X J :=
  { D with valid := fun x => D.valid x ∧ a x }

lemma Chart.Jet.cut {X J : Type} {D : Chart X J} {w f : X → ℝ} {n : ℕ}
    (h : D.Jet w n f) (a : X → Prop) : (D.cut a).Jet w n f := by
  induction n generalizing f with
  | zero => exact ⟨fun x p => h.val x p.1,fun i x p => h.cont i x p.1⟩
  | succ n ih =>
    rw [Jet] at h ⊢
    refine ⟨fun x p => h.1 x p.1,fun i => ?_⟩
    obtain ⟨g,t,b⟩ := h.2 i
    exact ⟨g,fun x p => t x p.1,ih b⟩

variable {I : Type} [DecidableEq I] {d R S B q : ℝ}
def window (I : Type) [DecidableEq I] (d B q : ℝ) :=
  (chart I (d-1) B).cut (fun x => q ≤ price (d-1) x.1)

def lengthCost (n : ℕ) (d B q r s : ℝ) :=
  |(index r s:ℝ)*((d-1)/B)/q| * ratioCost 1 n

lemma length_first (h : 1 < d) (p : 0 < q) (n : ℕ) (r s : ℝ) :
    (window I d B q).First n (lengthCost n d B q r s) (fun x => shift d r s x.1) := by
  let D := window I d B q
  let w := fun x : State I => price (d-1) x.1
  have k : D.Jet (fun x => 1*w x) n w := by
    simp only [one_mul]
    exact (price_jet n).cut _
  have b : D.Jet (fun x => 1*w x) n (fun _ => q) :=
    constant_jet _ _ (fun x a => by rw [abs_of_pos p,one_mul]; exact a.2)
  have a := (b.ratio k (fun x t => t.1.1)).scale ((index r s:ℝ)*((d-1)/B)/q)
  intro i
  cases i with
  | none =>
    refine ⟨_,fun x t => ?_,a⟩
    have y := t.1.1
    have u := (((hasDerivAt_id' (0:ℝ)).div_const B).const_add x.1)
    let F := fun z : ℝ => x.1+z/B
    have m0 : 0 < price (d-1) (F 0)+0 := by simpa [F] using y
    have l := (log_deriv m0).comp (h := F) 0 u
    have m := (l.const_add (-log d)).const_mul (index r s:ℝ)
    have c : Continuous (fun z => price (d-1) (x.1+z/B)) := by unfold price; fun_prop
    have z := m.congr_of_eventuallyEq (f₁ := fun z => shift d r s (x.1+z/B))
      ((c.continuousAt.eventually (lt_mem_nhds (show 0 < price (d-1) (x.1+0/B) by simpa only [zero_div,add_zero] using y))).mono
        fun _ g => shift_eq h g)
    convert z using 1
    · rfl
    simp only [jet,slope,w,F,zero_div,add_zero,Nat.factorial_zero,Nat.cast_one,one_mul]
    rw [← mul_div_assoc,div_mul_cancel₀ _ p.ne']
    ring
  | some j =>
    refine ⟨fun _ => 0,fun x _ => hasDerivAt_const (0:ℝ) (shift d r s x.1),?_⟩
    exact constant_jet _ _ (fun x t => by rw [abs_zero]; exact (abs_nonneg _).trans (a.val x t))

def logCost (n : ℕ) (d B q r s : ℝ) :=
  lengthCost n d B q r s + (ratioCost 1 n + ratioCost (2^(n+1)) n)

theorem mixed_test (h : 1 < d) (p : 0 < q) (u : 0 ≤ R) (v : 0 ≤ S)
    (A C : Finset I) (a : ∀ x, 0 < pile d R A x) (n : ℕ) (r s : ℝ)
    (f : Test) (k : SmoothBound n f 1) :
    let M := logCost n d B q r s
    (window I d B q).First n (2^n*(chainCost M n*M)) (fun x =>
      anti f (output d r s (pile d R A x) (pile d S C x) x.1)) := by
  apply Chart.primitive k _ (anti_deriv f)
  intro i
  obtain ⟨g,l,b⟩ := length_first (I := I) (B := B) h p n r s i
  obtain ⟨t,m,j⟩ := marked_jet (B := B) (e := d-1) A C (zero_lt_one.trans h) u v a n i
  refine ⟨_,fun x y => ?_,b.add (j.cut _)⟩
  simpa only [output,denom,sub_eq_add_neg,add_assoc,Pi.add_def,window,cut] using!
    (l x y).add (m x y.1)

end SparseLaw.Slope.LogInsert.Inward
