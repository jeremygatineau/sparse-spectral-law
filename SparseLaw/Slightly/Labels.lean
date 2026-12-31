module

public import SparseLaw.Tree.TwoType

@[expose] public section


/-! # Recursions on the binary tree with given labels

Let the vertices of the binary tree carry iid labels with law m. A map t(λ, x, y) computes the value at a
vertex from its label and the values at its two children. Cut the tree at depth n and put iid values with
law ν there. The value at the root is `run t n`. It depends on two independent families, the labels and the
boundary values.

Take two recursions t, t' with laws ν, ν' and the same labels, but independent boundary values at the depths
n and n'. The joint law of the two root values is `Joint t t' ν ν' n n'`. One more level of the tree is one
step of the joint recursion (`joint_succ`), and `Joint 0 n' = ν ⊗ ν'` if ν' is fixed by t' (`joint_zero`).
-/
open MeasureTheory ProbabilityTheory
noncomputable section
namespace SparseLaw.Slightly
open Stationary.Tree

section rearrange
variable {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
  {a : Measure A} {b : Measure B} {c : Measure C} {d : Measure D} [IsProbabilityMeasure a]
      [IsProbabilityMeasure b]
  [IsProbabilityMeasure c] [IsProbabilityMeasure d]

private lemma rearrange : MeasurePreserving (fun z : (A × B) × (C × D) => ((z.1.1, z.2.1), (z.1.2, z.2.2)))
    ((a.prod b).prod (c.prod d)) ((a.prod c).prod (b.prod d)) := by
  have h1 := measurePreserving_prodAssoc a b (c.prod d)
  have h2 := (MeasurePreserving.id a).prod ((measurePreserving_prodAssoc b c d).symm _)
  have h3 := (MeasurePreserving.id a).prod
      ((Measure.measurePreserving_swap (μ := b) (ν := c)).prod (MeasurePreserving.id d))
  have h4 := (MeasurePreserving.id a).prod (measurePreserving_prodAssoc c b d)
  have h5 := (measurePreserving_prodAssoc a c (b.prod d)).symm _
  exact h5.comp (h4.comp (h3.comp (h2.comp h1)))

end rearrange

section branch
variable {Λ Λ' Ω Ω' : Type*} [MeasurableSpace Λ] [MeasurableSpace Λ'] [MeasurableSpace Ω] [MeasurableSpace Ω']
  {m : Measure Λ} {m' : Measure Λ'} {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure m]
      [IsProbabilityMeasure m']
  [IsProbabilityMeasure P] [IsProbabilityMeasure P']

/-- The branching property: the label of the root and the two subtrees are independent, and the subtrees are
copies. -/
def Branches (P : Measure Ω) (m : Measure Λ) (l : Ω → Λ) (s : Bool → Ω → Ω) : Prop :=
  MeasurePreserving (fun w => (l w, (s false w, s true w))) P (m.prod (P.prod P))

/-- Two independent families of labels. -/
lemma Branches.prod {l : Ω → Λ} {s : Bool → Ω → Ω} {l' : Ω' → Λ'} {s' : Bool → Ω' → Ω'} (h : Branches P m l s)
    (h' : Branches P' m' l' s') :
    Branches (P.prod P') (m.prod m') (fun w => (l w.1, l' w.2)) (fun b w => (s b w.1, s' b w.2)) :=
  ((MeasurePreserving.id _).prod rearrange).comp (rearrange.comp (MeasurePreserving.prod h h'))

end branch

variable {Λ : Type} [MeasurableSpace Λ] (m : Measure Λ) [IsProbabilityMeasure m]

/-- The label of the root. -/
def root (w : Forest Λ) : Λ := w 0
/-- The two subtrees. -/
def sub (b : Bool) (w : Forest Λ) : Forest Λ := readAt (sideIndex b) (readAt Nat.succ w)

lemma root_meas : Measurable (root (Λ := Λ)) := measurable_pi_apply 0
lemma sub_meas (b : Bool) : Measurable (sub (Λ := Λ) b) := (measurable_readAt _).comp (measurable_readAt _)

lemma forest_branches : Branches (envMeasure m) m root sub := by
  have mr := measurable_readAt (α := Λ) Nat.succ
  have t := readAt_preserving m Nat.succ_injective
  have r : (envMeasure m).map root = m := infinitePi_eval _ 0
  have i1 : IndepFun (root (Λ := Λ)) (readAt Nat.succ) (envMeasure m) :=
    (indep_readAt _ (f := fun _ => 0) (g := Nat.succ) fun _ j => (Nat.succ_ne_zero j).symm).comp
      (φ := fun v : Forest Λ => v 0) (ψ := id) (by fun_prop) measurable_id
  have e1 : (envMeasure m).map (fun w => (root w, readAt Nat.succ w)) = m.prod (envMeasure m) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map root_meas.aemeasurable mr.aemeasurable).mp i1, r, t.map_eq]
  have e2 : (envMeasure m).map (fun w : Forest Λ => (readAt (sideIndex false) w, readAt (sideIndex true) w)) =
      (envMeasure m).prod (envMeasure m) := by
    have i := (indepFun_iff_map_prod_eq_prod_map_map (measurable_readAt _).aemeasurable
      (measurable_readAt _).aemeasurable).mp
      (indep_sides m false)
    rwa [(readAt_preserving m (sideIndex_injective _)).map_eq,
        (readAt_preserving m (sideIndex_injective _)).map_eq] at i
  have p1 : MeasurePreserving (fun w => (root w, readAt Nat.succ w)) (envMeasure m) (m.prod (envMeasure m)) :=
    ⟨root_meas.prodMk mr, e1⟩
  have p2 : MeasurePreserving (fun w : Forest Λ => (readAt (sideIndex false) w, readAt (sideIndex true) w))
      (envMeasure m)
      ((envMeasure m).prod (envMeasure m)) := ⟨(measurable_readAt _).prodMk (measurable_readAt _), e2⟩
  exact ((MeasurePreserving.id m).prod p2).comp p1

/-! ### Two recursions with the same labels -/

variable {E E' : Type} [MeasurableSpace E] [MeasurableSpace E']

/-- The value at the root, with boundary values at depth n. -/
def run (t : Λ × (E × E) → E) : ℕ → Forest Λ × Forest E → E
  | 0, w => root w.2
  | n+1, w => t (root w.1, (run t n (sub false w.1, sub false w.2), run t n (sub true w.1, sub true w.2)))

variable {t : Λ × (E × E) → E} {t' : Λ × (E' × E') → E'} (ht : Measurable t) (ht' : Measurable t')

include ht in
lemma run_meas (n : ℕ) : Measurable (run t n) := by
  induction n with
  | zero => exact root_meas.comp measurable_snd
  | succ n ih =>
    have p (b : Bool) : Measurable fun w : Forest Λ × Forest E => (sub b w.1, sub b w.2) :=
      ((sub_meas b).comp measurable_fst).prodMk ((sub_meas b).comp measurable_snd)
    exact ht.comp ((root_meas.comp measurable_fst).prodMk ((ih.comp (p false)).prodMk (ih.comp (p true))))

variable (t t') (ν : Measure E) (ν' : Measure E') [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']

/-- One step of the joint recursion. -/
def joint (π : Measure (E × E')) : Measure (E × E') :=
  (m.prod (π.prod π)).map fun z => (t (z.1, (z.2.1.1, z.2.2.1)), t' (z.1, (z.2.1.2, z.2.2.2)))

/-- The labels and the two families of boundary values. -/
def triple : Measure (Forest Λ × (Forest E × Forest E')) :=
    (envMeasure m).prod ((envMeasure ν).prod (envMeasure ν'))

instance : IsProbabilityMeasure (triple m ν ν') := by unfold triple; infer_instance

/-- The joint law of the root values, with the boundaries at the depths n and n'. -/
def Joint (n n' : ℕ) : Measure (E × E') :=
  (triple m ν ν').map fun w => (run t n (w.1, w.2.1), run t' n' (w.1, w.2.2))

include ht ht' in
lemma runs_meas (n n' : ℕ) : Measurable fun w : Forest Λ × (Forest E × Forest E') => (run t n (w.1, w.2.1),
    run t' n' (w.1, w.2.2)) :=
  ((run_meas ht n).comp (by fun_prop)).prodMk ((run_meas ht' n').comp (by fun_prop))

lemma joint_meas (ht : Measurable t) (ht' : Measurable t') : Measurable fun z : Λ × ((E × E') × (E × E')) =>
    (t (z.1, (z.2.1.1, z.2.2.1)), t' (z.1, (z.2.1.2, z.2.2.2))) :=
        (ht.comp (by fun_prop)).prodMk (ht'.comp (by fun_prop))

/-- One more level of the tree. -/
lemma joint_succ (ht : Measurable t) (ht' : Measurable t') (n n' : ℕ) :
    Joint m t t' ν ν' (n+1) (n'+1) = joint m t t' (Joint m t t' ν ν' n n') := by
  have b := (forest_branches m).prod ((forest_branches ν).prod (forest_branches ν'))
  have r := runs_meas t t' ht ht' n n'
  have p : MeasurePreserving _ (triple m ν ν') (Joint m t t' ν ν' n n') := ⟨r, rfl⟩
  have : IsProbabilityMeasure (Joint m t t' ν ν' n n') :=
      (Measure.isProbabilityMeasure_map_iff r.aemeasurable).2 inferInstance
  have q := ((measurePreserving_fst (μ := m) (ν := ν.prod ν')).prod (p.prod p)).comp b
  rw [joint, ← q.map_eq, Measure.map_map (joint_meas t t' ht ht') q.measurable]
  rfl

/-- A boundary with a fixed law gives this law at the root. -/
lemma run_law (ht' : Measurable t') (fix : (m.prod (ν'.prod ν')).map t' = ν') (n : ℕ) :
    ((envMeasure m).prod (envMeasure ν')).map (run t' n) = ν' := by
  induction n with
  | zero =>
    have := (forest_branches ν').map_eq
    have e : run t' 0 = root ∘ (Prod.snd : Forest Λ × Forest E' → Forest E') := rfl
    rw [e, ← Measure.map_map root_meas measurable_snd, Measure.map_snd_prod, measure_univ, one_smul]
    exact infinitePi_eval _ 0
  | succ n ih =>
    have b := (forest_branches m).prod (forest_branches ν')
    have p : MeasurePreserving (run t' n) ((envMeasure m).prod (envMeasure ν')) ν' := ⟨run_meas ht' n, ih⟩
    have q := ((measurePreserving_fst (μ := m) (ν := ν')).prod (p.prod p)).comp b
    conv_rhs => rw [← fix, ← q.map_eq, Measure.map_map ht' q.measurable]
    rfl

/-- At depth zero the two values are independent. -/
lemma joint_zero (ht' : Measurable t') (fix : (m.prod (ν'.prod ν')).map t' = ν') (n : ℕ) :
    Joint m t t' ν ν' 0 n = ν.prod ν' := by
  have a := (measurePreserving_prodAssoc (envMeasure m) (envMeasure ν) (envMeasure ν')).symm _
  have b := (Measure.measurePreserving_swap (μ := envMeasure m) (ν := envMeasure ν)).prod
      (MeasurePreserving.id (envMeasure ν'))
  have c := measurePreserving_prodAssoc (envMeasure ν) (envMeasure m) (envMeasure ν')
  have p : MeasurePreserving (run t' n) ((envMeasure m).prod (envMeasure ν')) ν' :=
      ⟨run_meas ht' n, run_law m t' ν' ht' fix n⟩
  have r : MeasurePreserving root (envMeasure ν) ν := ⟨root_meas, infinitePi_eval _ 0⟩
  exact ((r.prod p).comp (c.comp (b.comp a))).map_eq

end SparseLaw.Slightly
