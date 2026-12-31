module

public import SparseLaw.Slope.PowerBound
public import SparseLaw.Slope.BaseInverse

@[expose] public section


/-! # Insertion operators on pairs of tests

A mark of one type changes the output of its own type and that of the other type.
At every power at least two the operator has a bounded inverse, and all derivatives
of a solution are bounded. One operator on one test is the case of a zero second branch. -/
open MeasureTheory Set Filter Topology Real
open scoped BoundedContinuousFunction
noncomputable section
namespace SparseLaw.Slope.LogInsert
open Branch (actionCost cost cost_pos actionCost_nn)
open Branch.Powers (firstCost)

/-- Two families of operators on pairs, the second one after exchanging the two entries. -/
def crossed {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (A B : Bool → X →L[ℝ] X) : (Bool → X) →L[ℝ] (Bool → X) :=
  ContinuousLinearMap.pi fun i => (A i).comp (ContinuousLinearMap.proj i)+(B i).comp (ContinuousLinearMap.proj !i)

/-- For each type of the mark, the change of the output of the same and of the other type. -/
structure Couple (Ω : Type) [MeasurableSpace Ω] where
  own : Bool → Branch Ω
  other : Bool → Branch Ω

namespace Couple
variable {Ω : Type} [MeasurableSpace Ω] (P : Couple Ω) {B D l δ γ E M : ℝ} {w : Test} {j n : ℕ}

abbrev Pair := Bool → C1

def T (j : ℕ) (f : Bool → ℝ → ℝ) (h : Bool) (u : ℝ) := (P.own h).T j (f h) u+(P.other h).T j (f !h) u
def low (j : ℕ) (f : Bool → ℝ → ℝ) (h : Bool) (u : ℝ) :=
  (P.own h).lowerTerm j (f h) u+(P.other h).lowerTerm j (f !h) u

def Solves (j : ℕ) (γ : ℝ) (f y : Bool → ℝ → ℝ) := ∀ h u, f h u-γ*P.T j f h u = y h u

structure Powers (n : ℕ) (B D : ℝ) : Prop where
  own : ∀ h, (P.own h).Powers n B
  other : ∀ h, (P.other h).Powers n B
  mass : ∀ h, (P.own h).mass+(P.other h).mass ≤ D

structure Margin (w : Test) (l δ : ℝ) : Prop where
  lp : 0 < l
  dp : 0 < δ
  lo : ∀ u, l ≤ w u
  loss : ∀ h u, (P.own h).J w u+(P.other h).J w u ≤ w u-δ

variable {P}

lemma Powers.lower (p : P.Powers (n+1) B D) : P.Powers n B D := ⟨fun h => (p.own h).lower,fun h => (p.other h).lower,p.mass⟩
lemma Powers.first (p : P.Powers (n+1) B D) : P.Powers 1 B D :=
  ⟨fun h => (p.own h).restrict (by omega),fun h => (p.other h).restrict (by omega),p.mass⟩
lemma Powers.pos (p : P.Powers n B D) : 0 ≤ B ∧ 0 ≤ D :=
  ⟨(p.own true).pos,(add_nonneg (P.own true).mass_nn (P.other true).mass_nn).trans (p.mass true)⟩

/-- A weighted bound for the larger of two tests. -/
lemma weighted (f : Bool → Test) {A : ℝ} (lp : 0 < l) (dp : 0 < δ) (lo : ∀ u, l ≤ w u)
    (ineq : ∀ R ≥ 0, (∀ h u, |f h u| ≤ R*w u) → ∀ h u, |f h u| ≤ A+R*(w u-δ)) (h : Bool) :
    ‖f h‖ ≤ A/δ*‖w‖ := by
  let F : Test := |f true| ⊔ |f false|
  have e (u : ℝ) : F u = max |f true u| |f false u| := rfl
  have le (h : Bool) (u : ℝ) : |f h u| ≤ F u := by cases h <;> simp [e]
  have pos (u : ℝ) : |F u| = F u := abs_of_nonneg ((abs_nonneg _).trans (le true u))
  have H := Branch.weighted F w (A := A) lp dp lo fun R r g u => by
    rw [pos,e]
    have := ineq R r fun h u => (le h u).trans ((pos u).symm.trans_le (g u))
    exact max_le (this true u) (this false u)
  exact ((f h).norm_le ((norm_nonneg F).trans H)).mpr fun u => (le h u).trans (((le_abs_self _).trans (F.norm_coe_le_norm u)).trans H)

lemma Margin.estimate (m : P.Margin w l δ) (p : 2 ≤ j) (g : γ ∈ Icc (0:ℝ) 1) (f : Bool → Test)
    (e : ∀ h u, |f h u-γ*P.T j (fun h => f h) h u| ≤ E) (h : Bool) : ‖f h‖ ≤ E/δ*‖w‖ := by
  refine weighted f m.lp m.dp m.lo (fun R r b h u => (Branch.error g (e h u)).trans (add_le_add le_rfl ?_)) h
  refine (abs_add_le _ _).trans ((add_le_add ((P.own h).power_le p (f h) (b h) u)
    ((P.other h).power_le p (f !h) (b !h) u)).trans ?_)
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (m.loss h u) r

lemma Margin.unique (m : P.Margin w l δ) (p : 2 ≤ j) (g : γ ∈ Icc (0:ℝ) 1) {f k : Bool → Test} {y : Bool → ℝ → ℝ}
    (a : P.Solves j γ (fun h => f h) y) (b : P.Solves j γ (fun h => k h) y) : f = k := by
  have t (Q : Branch Ω) (f k : Test) (u : ℝ) : Q.T j (f-k : Test) u = Q.T j f u-Q.T j k u := by
    unfold Branch.T Branch.act
    rw [← integral_sub (Q.power_int j f u) (Q.power_int j k u)]
    exact integral_congr_ae (.of_forall fun z => by simp [mul_sub])
  funext h
  have := m.estimate (E := 0) p g (fun h => f h-k h) (fun h u => by
    simp only [T] at a b ⊢
    rw [t,t,sub_apply,abs_nonpos_iff]
    have := a h u
    have := b h u
    simp only [T] at *
    linarith) h
  rw [zero_div,zero_mul,norm_le_zero_iff] at this
  exact sub_eq_zero.mp this

namespace Powers
section operator
variable (h : P.Powers 1 B D) (p : 1 ≤ j)

def operator : Pair →L[ℝ] Pair :=
  crossed (X := C1) (fun i => (h.own i).operator p) fun i => (h.other i).operator p

def system (γ : ℝ) : Pair →L[ℝ] Pair := Probe.along (X := Pair) (h.operator p) γ

lemma value (γ : ℝ) (f : Pair) (i : Bool) (u : ℝ) :
    (h.system p γ f i).val u = (f i).val u-γ*P.T j (fun i => (f i).val) i u := rfl

lemma slope (γ : ℝ) (f : Pair) (i : Bool) (u : ℝ) :
    (h.system p γ f i).slope u = (f i).slope u-
      γ*(P.low j (fun i => (f i).val) i u+P.T (j+1) (fun i => (f i).slope) i u) := by
  have a := (((h.own i).action_deriv p (f i) u).add ((h.other i).action_deriv p (f !i) u)).const_mul γ
  have b := ((f i).deriv u).sub a
  refine ((h.system p γ f i).deriv u).unique (b.congr_deriv ?_)
  unfold low T
  ring

include h p in
lemma low_bound (f : Bool → Test) {A : ℝ} (a : ∀ i, ‖f i‖ ≤ A) (i : Bool) (u : ℝ) :
    |P.low j (fun i => f i) i u| ≤ B*D*A := by
  have b := h.pos.1
  have A0 := (norm_nonneg _).trans (a true)
  have x := ((h.own i).lower_bound le_rfl p (f i) u).trans (mul_le_mul_of_nonneg_left (a i) (mul_nonneg b (P.own i).mass_nn))
  have y := ((h.other i).lower_bound le_rfl p (f !i) u).trans (mul_le_mul_of_nonneg_left (a !i) (mul_nonneg b (P.other i).mass_nn))
  refine ((abs_add_le _ _).trans (add_le_add x y)).trans ?_
  rw [← add_mul,← mul_add]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h.mass i) b) A0

end operator

lemma firstCost_nn (m : P.Margin w l δ) (h : P.Powers 1 B D) : 0 ≤ firstCost w δ B D := by
  obtain ⟨b,d⟩ := h.pos
  have := m.dp
  unfold firstCost
  positivity

theorem lower_system (h : P.Powers 1 B D) (m : P.Margin w l δ) (p : 2 ≤ j) (g : γ ∈ Icc (0:ℝ) 1) (f : Pair) :
    ‖f‖ ≤ firstCost w δ B D*‖h.system (by omega : 1 ≤ j) γ f‖ := by
  have v : 1 ≤ j := by omega
  let A := h.system v γ f
  obtain ⟨b,d⟩ := h.pos
  have z := m.dp
  have i (k : Bool) : ‖(f k).val‖ ≤ ‖w‖/δ*‖A‖ := by
    refine (m.estimate p g (fun k => (f k).val) (E := ‖A‖) (fun k u => ?_) k).trans_eq (by ring)
    exact (((A k).val.norm_coe_le_norm u).trans (A k).val_le).trans (norm_le_pi_norm A k)
  have a (k : Bool) : ‖(f k).slope‖ ≤ (‖A‖+B*D*(‖w‖/δ*‖A‖))/δ*‖w‖ := by
    refine m.estimate (Nat.le_succ_of_le p) g (fun k => (f k).slope) (fun k u => ?_) k
    have t : |(A k).slope u| ≤ ‖A‖ := (((A k).slope.norm_coe_le_norm u).trans (A k).slope_le).trans (norm_le_pi_norm A k)
    rw [h.slope] at t
    have r := (mul_le_of_le_one_left (abs_nonneg _) g.2).trans (h.low_bound v (fun k => (f k).val) i k u)
    rw [show (f k).slope u-γ*P.T (j+1) (fun k => (f k).slope) k u =
      (f k).slope u-γ*(P.low j (fun k => (f k).val) k u+P.T (j+1) (fun k => (f k).slope) k u)+
        γ*P.low j (fun k => (f k).val) k u by ring]
    exact (abs_add_le _ _).trans (add_le_add t (by rwa [abs_mul,abs_of_nonneg g.1]))
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (firstCost_nn m h) (norm_nonneg A))).mpr fun k => ?_
  change max ‖(f k).val‖ ‖(f k).slope‖ ≤ firstCost w δ B D*‖A‖
  unfold firstCost
  dsimp only
  rw [add_mul]
  exact max_le ((i k).trans (le_add_of_nonneg_right (by positivity)))
    ((a k).trans (le_add_of_nonneg_of_le (by positivity) (le_of_eq (by ring))))

theorem solve (h : P.Powers 1 B D) (m : P.Margin w l δ) (p : 2 ≤ j) (g : γ ∈ Icc (0:ℝ) 1) (y : Pair) :
    ∃ k : Pair, P.Solves j γ (fun h => (k h).val) fun h => (y h).val := by
  have v : 1 ≤ j := by omega
  have c : 0 < firstCost w δ B D+1 := by linarith [firstCost_nn m h]
  obtain ⟨k,⟨s,_⟩,_⟩ := Base.invert (X := Pair) (h.operator v) (fun r x => h.system v r x) (fun _ _ => rfl) c
    (fun r t f => (h.lower_system m p t f).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))) γ g y
  exact ⟨k,fun i u => by rw [← h.value v,s]⟩

end Powers

lemma Powers.differentiated (h : P.Powers 1 B D) (p : 1 ≤ j) {f : Pair} {y : Bool → ℝ → ℝ}
    (a : ∀ i, SmoothBound 1 (y i) M) (e : P.Solves j γ (fun i => (f i).val) y) :
    P.Solves (j+1) γ (fun i => (f i).slope) (fun i u => deriv (y i) u+γ*P.low j (fun i => (f i).val) i u) := by
  intro i u
  have t := ((f i).deriv u).sub ((((h.own i).action_deriv p (f i) u).add
    ((h.other i).action_deriv p (f !i) u)).const_mul γ)
  have v : ((⇑(f i).val-fun u => γ*(((P.own i).T j (f i).val+(P.other i).T j (f !i).val) u))) = y i := funext (e i)
  have t := t.congr_deriv (g' := (f i).slope u-γ*(P.low j (fun i => (f i).val) i u+P.T (j+1) (fun i => (f i).slope) i u))
    (by unfold low T; ring)
  have := (v ▸ t).unique ((a i).diff u)
  linarith

/-- All derivatives of a solution are bounded. At the first power a bound for the solution
itself and its derivative is part of the hypothesis. -/
theorem bootstrap (m : P.Margin w l δ) (e : 0 < E) (h : P.Powers (n+1) B D) (p : 1 ≤ j) (g : γ ∈ Icc (0:ℝ) 1)
    {f : Pair} {y : Bool → ℝ → ℝ} (a : ∀ i, SmoothBound (n+1) (y i) M)
    (s : P.Solves j γ (fun i => (f i).val) y) (c : j = 1 → ‖f‖ ≤ E*M) (i : Bool) :
    SmoothBound (n+1) (f i).val (cost w δ B D E n*M) := by
  have t := (a true).nn
  induction n generalizing j f y M i with
  | zero =>
    refine (f i).smooth_one.mono ((norm_le_pi_norm f i).trans ?_)
    rcases p.eq_or_lt with rfl|q
    · exact (c rfl).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) t)
    · have : h.system p γ f = fun i => (a i).toC1 := funext fun i => C1.ext fun u => (h.value p γ f i u).trans (s i u)
      have r := h.lower_system m q g f
      rw [this] at r
      exact (r.trans (mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg t).mpr fun i => (a i).norm)
        (Powers.firstCost_nn m h))).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) t)
  | succ n ih =>
    let L := cost w δ B D E n
    let K := actionCost (n+1) B D
    obtain ⟨b,d⟩ := h.pos
    have r : 0 < L := cost_pos e b d n
    have k : 0 ≤ K := actionCost_nn (n+1) b d
    have u (i : Bool) : SmoothBound (n+1) (f i).val (L*M) := ih h.lower p (fun i => (a i).lower) s c i t
    let Y := fun i v => deriv (y i) v+γ*P.low j (fun i => (f i).val) i v
    have target (i : Bool) : SmoothBound (n+1) (Y i) ((1+K*L)*M) := by
      have x := ((h.own i).remainder le_rfl p (u i)).add ((h.other i).remainder le_rfl p (u !i))
      have e : actionCost (n+1) B (P.own i).mass*(L*M)+actionCost (n+1) B (P.other i).mass*(L*M) ≤ K*(L*M) := by
        rw [← add_mul]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        unfold K actionCost
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (h.mass i) (by have := SmoothBound.comp_nonneg b (n+1); positivity)
      refine ((a i).prime.add ((x.mono e).scale γ)).mono ?_
      rw [abs_of_nonneg g.1]
      linarith only [mul_le_of_le_one_left (by positivity : 0 ≤ K*(L*M)) g.2]
    have v : P.Solves (j+1) γ (fun i => (f i).slope) Y :=
      h.first.differentiated p (fun i => (a i).restrict (by omega)) s
    obtain ⟨k',z⟩ := h.first.solve m (by omega : 2 ≤ j+1) g fun i => (target i).toC1
    have eq (i : Bool) : (f i).slope = (k' i).val := congrFun (m.unique (by omega) g v z) i
    simp only [eq] at v
    have w' := ih h.lower (by omega : 1 ≤ j+1) target v (by omega) i (by positivity)
    refine SmoothBound.step (fun x => ((u i).val x).trans ?_) (f i).deriv ?_
    · rw [cost]
      change L*M ≤ L*(1+K*L)*M
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right r.le (le_add_of_nonneg_right (by positivity))) t
    · rw [eq,cost]
      exact w'.mono (by dsimp only [L,K]; exact le_of_eq (by ring))

end Couple
end SparseLaw.Slope.LogInsert
