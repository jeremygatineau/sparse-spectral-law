module

public import SparseLaw.Tree.FixedPoint
public import SparseLaw.Tree.Mixture

@[expose] public section


/-! The two-type Poisson tree, built from an iid sequence.

An environment `w : ℕ → ℕ` is a sequence of iid Poisson(d) counts with law `poisson d`. The even
coordinates describe the U-side of the root and the odd ones the V-side (`sideIndex`). Within one side,
coordinate 0 holds the number of children and the block `childIndex i` is the environment of child i.
Blocks along disjoint injections are independent copies of the whole environment, which is the
branching property. No tree has to be constructed.

For a message x on environments, `branchInput` is therefore the input η + d⁻¹ Σ x(child) with a
Poisson number of iid children. `pair_law` gives the law of the two inputs at the root, `map_step`
the law of one update, and `root_step` states the same as a `Step`. -/
open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
namespace SparseLaw.Stationary.Tree
open PoissonLaw PoissonMoments

/-- A sequence of labels, one for each potential vertex. -/
abbrev Forest (α : Type) := ℕ → α
/-- The environment of the Poisson tree: the offspring counts. -/
abbrev Env := Forest ℕ

variable {α : Type} [MeasurableSpace α] (m : Measure α) [IsProbabilityMeasure m]

/-! ### Independent blocks of an iid sequence -/

/-- The law of an iid sequence of labels. -/
def envMeasure := Measure.infinitePi fun _ : ℕ => m
instance : IsProbabilityMeasure (envMeasure m) := by unfold envMeasure; infer_instance

/-- The block of coordinates listed by f. -/
def readAt (f : ℕ → ℕ) (w : Forest α) := fun i => w (f i)

lemma measurable_readAt (f : ℕ → ℕ) : Measurable (readAt (α := α) f) :=
  measurable_pi_iff.mpr fun _ => measurable_pi_apply _

/-- A block is a copy of the whole environment. -/
lemma readAt_preserving {f : ℕ → ℕ} (hf : Function.Injective f) :
    MeasurePreserving (readAt f) (envMeasure m) (envMeasure m) :=
  ⟨measurable_readAt f, infinitePi_map_reindex m hf⟩

/-- Blocks with disjoint ranges are independent. -/
lemma indep_readAt {f g : ℕ → ℕ} (h : ∀ i j, f i ≠ g j) :
    IndepFun (readAt f) (readAt g) (envMeasure m) := by
  have ind : iIndepFun (fun i (w : Forest α) => w i) (envMeasure m) :=
    indep_coordinates_of_map (fun _ : ℕ => m) measurable_id Measure.map_id
  have dis : Disjoint (Set.range f) (Set.range g) :=
    Set.disjoint_range_iff.mpr h
  exact (ind.indepFun_set _ _ dis fun i => measurable_pi_apply i).comp
    (φ := fun v i => v ⟨f i, Set.mem_range_self i⟩) (ψ := fun v i => v ⟨g i, Set.mem_range_self i⟩)
    (by fun_prop) (by fun_prop)

/-- The values of x on a family of disjoint blocks are iid. -/
lemma map_blocks {f : ℕ → ℕ → ℕ} (hf : Function.Injective (Function.uncurry f))
    {x : Forest α → ℝ} (mx : Measurable x) :
    (envMeasure m).map (fun w i => x (readAt (f i) w)) =
      Measure.infinitePi (fun _ : ℕ => (envMeasure m).map x) := by
  rw [← Measure.infinitePi_map_pi (fun _ : ℕ => envMeasure m) fun _ => mx]
  unfold envMeasure
  rw [← Measure.infinitePi_map_curry (fun _ _ : ℕ => m), ← infinitePi_map_reindex m hf,
    Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-! ### Addresses -/

/-- Within one side: coordinate 0 is the count and the rest is split among the children. -/
def childIndex (i k : ℕ) := Nat.pair i k + 1

lemma childIndex_injective : Function.Injective (Function.uncurry childIndex) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ e
  exact Nat.pairEquiv.injective (Nat.succ.inj e)

/-- Even coordinates belong to the U-side (false), odd ones to the V-side (true). -/
def sideIndex (s : Bool) (k : ℕ) := 2*k + s.toNat

lemma sideIndex_injective (s : Bool) : Function.Injective (sideIndex s) := by
  intro a b h; dsimp [sideIndex] at h; omega

/-- The two sides of the root are independent. -/
lemma indep_sides (s : Bool) :
    IndepFun (readAt (sideIndex s)) (readAt (sideIndex !s)) (envMeasure m) :=
  indep_readAt m fun i j => by cases s <;> simp [sideIndex] <;> omega

/-- The environment of child i on side b. -/
def childAt (b : Bool) (i : ℕ) (w : Forest α) :=
  readAt (childIndex i) (readAt (sideIndex b) w)

lemma child_preserving (b : Bool) (i : ℕ) :
    MeasurePreserving (childAt b i) (envMeasure m) (envMeasure m) :=
  (readAt_preserving m fun j k e =>
    congrArg Prod.snd (childIndex_injective (a₁ := (i, j)) (a₂ := (i, k)) e)).comp
    (readAt_preserving m (sideIndex_injective b))

/-- The branching structure on environments. A vertex is the environment seen from it, and `count` reads the
number of its children off its label. -/
def countedTree (count : α → ℕ) : LogRatio.Tree (Forest α) where
  size w s := count (w (sideIndex s 0))
  child w s i := childAt s i.val w

/-! ### The Poisson tree -/

/-- The law of the Poisson tree. -/
def poisson (d : ℝ≥0) := envMeasure (poissonMeasure d)
instance (d : ℝ≥0) : IsProbabilityMeasure (poisson d) := by unfold poisson; infer_instance

/-- The Poisson tree: the labels are the counts. -/
abbrev offspring := countedTree (id : ℕ → ℕ)

variable {d : ℝ≥0} {x y : Env → ℝ}

/-- An almost sure property holds almost surely at all children. -/
lemma children_ae {p : Env → Prop} (h : ∀ᵐ w ∂poisson d, p w) :
    ∀ᵐ w ∂poisson d, ∀ b i, p (offspring.child w b i) := by
  have H : ∀ᵐ w ∂poisson d, ∀ b i, p (childAt b i w) := ae_all_iff.mpr fun b => ae_all_iff.mpr fun i =>
    (child_preserving (poissonMeasure d) b i).quasiMeasurePreserving.ae h
  exact H.mono fun _ hw b i => hw b i.val

/-- The messages of all potential children in one side block. -/
def childMessages (x : Env → ℝ) (w : Env) := fun i => x (readAt (childIndex i) w)

/-- The messages of the children on the V-side, as an infinite sequence. -/
def childMessage (y : Env → ℝ) (i : ℕ) (w : Env) : ℝ :=
  y (readAt (childIndex i) (readAt (sideIndex true) w))

/-- The input as a function of one side block. -/
def inputAt (d : ℝ≥0) (η : ℝ) (x : Env → ℝ) (w : Env) := inputSum d η (w 0) (childMessages x w)

/-- An input reads one side block only. -/
lemma branchInput_eq (d : ℝ≥0) (η : ℝ) (s : Bool) (x : Env → ℝ) :
    branchInput offspring d η s x = inputAt d η x ∘ readAt (sideIndex s) := by
  funext w
  exact congrArg (fun z => η + z / (d:ℝ))
    (Fin.sum_univ_eq_sum_range (fun i => x (readAt (childIndex i) (readAt (sideIndex s) w))) _)

lemma measurable_childMessages (mx : Measurable x) : Measurable (childMessages x) :=
  measurable_pi_iff.mpr fun i => mx.comp (measurable_readAt (childIndex i))

lemma measurable_inputSum_uncurry (d : ℝ≥0) (η : ℝ) :
    Measurable (fun z : ℕ × (ℕ → ℝ) => inputSum d η z.1 z.2) :=
  measurable_from_prod_countable_right fun n => measurable_inputSum d η n

lemma measurable_inputAt (d : ℝ≥0) (η : ℝ) (mx : Measurable x) : Measurable (inputAt d η x) :=
  (measurable_inputSum_uncurry d η).comp ((measurable_pi_apply 0).prodMk (measurable_childMessages mx))

lemma measurable_branchInput (d : ℝ≥0) (η : ℝ) (mx : Measurable x) (s : Bool) :
    Measurable (branchInput offspring d η s x) := by
  rw [branchInput_eq]; exact (measurable_inputAt d η mx).comp (measurable_readAt _)

lemma measurable_step (d : ℝ≥0) (η q : ℝ) (mx : Measurable x) (my : Measurable y) :
    Measurable (step offspring d q η x y) :=
  (measurable_message q).comp ((measurable_branchInput d η my false).prodMk (measurable_branchInput d η mx true))

lemma measurable_iter (d : ℝ≥0) (η q : ℝ) (n : ℕ) (s : Bool) : Measurable (iter offspring d q η n s) := by
  induction n generalizing s with
  | zero => exact measurable_const
  | succ n ih => exact measurable_step d η q (ih s) (ih (!s))

/-! ### The law of the inputs at the root -/

/-- The count is independent of the messages of the children, which are iid. -/
lemma map_count_childMessages (mx : Measurable x) :
    (poisson d).map (fun w => (w 0, childMessages x w)) =
      (poissonMeasure d).prod (iidLaw ⟨(poisson d).map x, inferInstance⟩) := by
  have ind : IndepFun (fun w : Env => w 0) (childMessages x) (poisson d) :=
    (indep_readAt _ (f := fun _ => 0) (g := Nat.succ) fun _ j => (Nat.succ_ne_zero j).symm).comp
      (φ := fun v : Env => v 0) (ψ := fun v i => x (readAt (Nat.pair i) v))
      (by fun_prop) (measurable_pi_iff.mpr fun i => mx.comp (measurable_readAt _))
  rw [(indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply 0).aemeasurable
    (measurable_childMessages mx).aemeasurable).mp ind,
    show (poisson d).map (fun w => w 0) = poissonMeasure d from infinitePi_eval _ 0]
  exact congrArg (Measure.prod _) (map_blocks _ childIndex_injective mx)

/-- The two inputs are independent, since they read different sides. -/
lemma input_indep (η : ℝ) (mx : Measurable x) (my : Measurable y) :
    IndepFun (branchInput offspring d η false y) (branchInput offspring d η true x) (poisson d) := by
  rw [branchInput_eq, branchInput_eq]
  exact (indep_sides _ false).comp (measurable_inputAt d η my) (measurable_inputAt d η mx)

/-- An input has the law of the Poisson mixture. -/
lemma input_law (η : ℝ) (mx : Measurable x) (s : Bool) :
    (poisson d).map (branchInput offspring d η s x) =
      (mixture d η ⟨(poisson d).map x, inferInstance⟩).law := by
  have mg := measurable_inputSum_uncurry d η
  rw [branchInput_eq, ← Measure.map_map (measurable_inputAt d η mx) (measurable_readAt _),
    show (poisson d).map _ = poisson d from (readAt_preserving _ (sideIndex_injective s)).map_eq]
  change (poisson d).map ((fun z : ℕ × (ℕ → ℝ) => inputSum d η z.1 z.2) ∘ fun w => (w 0, childMessages x w)) = _
  rw [← Measure.map_map mg ((measurable_pi_apply 0).prodMk (measurable_childMessages mx)),
    map_count_childMessages mx]
  ext t ht
  rw [Measure.map_apply mg ht, Measure.prod_apply (mg ht), lintegral_countable', mixture,
    Measure.sum_apply _ ht]
  refine tsum_congr fun n => ?_
  rw [smul_apply, Measure.map_apply (measurable_inputSum d η n) ht, smul_eq_mul, mul_comm]
  rfl

/-- The inputs (U, V) at the root are independent Poisson mixtures. -/
lemma pair_law (η : ℝ) (mx : Measurable x) (my : Measurable y) :
    (poisson d).map (fun w => (branchInput offspring d η false y w, branchInput offspring d η true x w)) =
      (mixture d η ⟨(poisson d).map y, inferInstance⟩).law.prod
        (mixture d η ⟨(poisson d).map x, inferInstance⟩).law := by
  rw [(indepFun_iff_map_prod_eq_prod_map_map (measurable_branchInput d η my false).aemeasurable
    (measurable_branchInput d η mx true).aemeasurable).mp (input_indep η mx my), input_law η my, input_law η mx]

/-- The law of one update. -/
lemma map_step (η q : ℝ) (mx : Measurable x) (my : Measurable y) :
    (poisson d).map (step offspring d q η x y) =
      ((mixture d η ⟨(poisson d).map y, inferInstance⟩).law.prod
        (mixture d η ⟨(poisson d).map x, inferInstance⟩).law).map (message q) := by
  rw [← pair_law η mx my, Measure.map_map (measurable_message q)
    ((measurable_branchInput d η my false).prodMk (measurable_branchInput d η mx true))]
  rfl

/-- One step at the root of the Poisson tree, for any measurable message. -/
theorem root_step (d : ℝ≥0) (η : ℝ) (my : Measurable y) :
    (poisson d).map (fun w =>
      (branchInput offspring d η false y w, branchInput offspring d η true y w)) =
      inputPair d η ⟨(poisson d).map y, inferInstance⟩ ∧
    Step (poisson d) d η y (branchInput offspring d η false y) (branchInput offspring d η true y)
      (childMessage y) := by
  let a : RealLaw := ⟨(poisson d).map y, inferInstance⟩
  have law := input_law (d := d) η my
  have mt := measurable_branchInput d η my
  have mc : Measurable (fun w i => childMessage y i w) :=
    (measurable_childMessages my).comp (measurable_readAt (sideIndex true))
  have ec : (poisson d).map (fun w i => childMessage y i w) = iidLaw a := by
    change (poisson d).map (childMessages y ∘ readAt (sideIndex true)) = _
    rw [← Measure.map_map (measurable_childMessages my) (measurable_readAt _), poisson,
      (readAt_preserving _ (sideIndex_injective true)).map_eq]
    exact map_blocks _ childIndex_injective my
  refine ⟨pair_law η my my, {
    independent := input_indep η my my
    copies := ⟨(mt false).aemeasurable, (mt true).aemeasurable, (law false).trans (law true).symm⟩
    measurable := fun i => (measurable_pi_apply i).comp mc
    iid := indep_coordinates_of_map (fun _ : ℕ => a.law) mc ec
    children := fun i => ⟨((measurable_pi_apply i).comp mc).aemeasurable, my.aemeasurable, ?_⟩
    mix := (law true).trans ?_ }⟩
  · change (poisson d).map ((fun z : ℕ → ℝ => z i) ∘ fun w i => childMessage y i w) = _
    rw [← Measure.map_map (measurable_pi_apply i) mc, ec]
    exact infinitePi_eval (fun _ : ℕ => a.law) i
  · change (mixture d η a).law = _
    simp only [mixture, ← ec, Measure.map_map (measurable_inputSum d η _) mc]
    rfl

end SparseLaw.Stationary.Tree
