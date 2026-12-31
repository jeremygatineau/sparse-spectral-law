module

public import SparseLaw.Agenda.Atom
public import SparseLaw.Agenda.Local
public import SparseLaw.Agenda.Packing
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # The zero atom and the giant component

Let s be the positive solution of s = 1 - exp(-d s). The limiting law of the eigenvalues satisfies
μ({0}) ≥ 1 - s², and even μ({0}) > 1 - s² (`zero_atom_strict` in `Agenda/ZeroAtom`).

The number of nonzero eigenvalues is at most the size of a largest cycle packing. A packed vertex has walks of every
length in both directions, which in the local limit has probability s². This gives the first bound.

A packing is a permutation. So of two vertices with the same single successor y at most one is packed. Every y with two
such predecessors, which start long walks away from y, costs one more vertex. The local limit gives such y a positive
probability. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Finset
open SpectralEdge SpectralEdge.TreeSpace SpectralEdge.Neighborhood
namespace SparseLaw.Agenda

variable {d s : ℝ} {n k m : ℕ} {ω : Bernoulli.Ω n}

/-! ### One graph -/

lemma walk_pred {V : Type} {E : V → V → Prop} {v : V} : WalkAt E v (k+1) → WalkAt E v k := by
  induction k generalizing v with
  | zero => exact fun _ => trivial
  | succ k ih => exact fun ⟨w, e, h⟩ => ⟨w, e, ih h⟩

/-- y is the only successor of x. -/
def Sole (ω : Bernoulli.Ω n) (x y : Fin n) : Prop := Edge ω x y ∧ ∀ z, Edge ω x z → z = y

/-- The vertex i has long walks in both directions. -/
def Core (ω : Bernoulli.Ω n) (k : ℕ) (i : Fin n) : Prop :=
  WalkAt (Edge ω) i (k+1) ∧ WalkAt (fun x y => Edge ω y x) i (k+1)

/-- Two vertices with the single successor y, and long walks away from this pair. -/
def Fork (ω : Bernoulli.Ω n) (k : ℕ) (y : Fin n) : Prop :=
  WalkAt (Edge ω) y (k+1) ∧ ∃ x₁ x₂, x₁ ≠ x₂ ∧ (Sole ω x₁ y ∧ WalkAt (fun x y => Edge ω y x) x₁ (k+1)) ∧
    Sole ω x₂ y ∧ WalkAt (fun x y => Edge ω y x) x₂ (k+1)

/-- The vertices outside the core and the forks are lost for every packing, and so are zero eigenvalues. -/
def Lost (ω : Bernoulli.Ω n) (k : ℕ) (i : Fin n) : Prop := ¬ Core ω k i ∨ Fork ω k i

open Classical in
lemma lost_le (ω : Bernoulli.Ω n) (k : ℕ) : #{i | Lost ω k i} + packing (Edge ω) ≤ n := by
  obtain ⟨S, pack, card⟩ := exists_packed (Edge ω)
  have core (i) (hi : i ∈ S) : Core ω k i := pack.walks hi (k+1)
  obtain ⟨σ, inv, step⟩ := pack
  -- each fork y has a predecessor in the core that is not packed
  have pick (y : Fin n) (hy : Fork ω k y) : ∃ x, x ∉ S ∧ Core ω k x ∧ Sole ω x y := by
    obtain ⟨out, x₁, x₂, ne, ⟨a₁, b₁⟩, a₂, b₂⟩ := hy
    by_cases h : x₁ ∈ S
    · refine ⟨x₂, fun h' => ne (σ.injective ?_), ⟨⟨y, a₂.1, walk_pred out⟩, b₂⟩, a₂⟩
      rw [a₁.2 _ (step _ h), a₂.2 _ (step _ h')]
    · exact ⟨x₁, h, ⟨⟨y, a₁.1, walk_pred out⟩, b₁⟩, a₁⟩
  choose! f hf using pick
  have inj : Set.InjOn f {y | Fork ω k y} := fun y hy z hz e =>
    (hf z hz).2.2.2 y (e ▸ (hf y hy).2.2.1)
  have fc (y) (h : Fork ω k y) : Core ω k y := by
    obtain ⟨out, x₁, -, -, ⟨a, b⟩, -⟩ := h
    exact ⟨out, x₁, a.1, walk_pred b⟩
  let g (i : Fin n) : Fin n := if Fork ω k i then f i else i
  have disj : Disjoint (image g {i | Lost ω k i}) S := by
    rw [disjoint_left]
    intro x hx hS
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
    by_cases h : Fork ω k i
    · simp only [g, h, ite_true] at hS; exact (hf i h).1 hS
    · simp only [g, h, ite_false] at hS
      exact ((mem_filter.1 hi).2.resolve_right h) (core i hS)
  have ginj : Set.InjOn g ({i | Lost ω k i} : Finset (Fin n)) := by
    intro x hx y hy e
    have hx := (mem_filter.1 (mem_coe.1 hx)).2
    have hy := (mem_filter.1 (mem_coe.1 hy)).2
    by_cases a : Fork ω k x <;> by_cases b : Fork ω k y <;> simp only [g, a, b, ite_true, ite_false] at e
    · exact inj a b e
    · exact absurd (e ▸ (hf x a).2.1) (hy.resolve_right b)
    · exact absurd (e ▸ (hf y b).2.1) (hx.resolve_right a)
    · exact e
  rw [← card, ← card_image_of_injOn ginj, ← card_union_of_disjoint disj]
  exact (card_le_univ _).trans_eq (Fintype.card_fin n)

/-- There are at least n - L zero eigenvalues. -/
lemma le_zeros (ω : Bernoulli.Ω n) : n ≤ zeros ω + packing (Edge ω) := by
  have h := nonzero_le (M := Bernoulli.matrix ω) (E := Edge ω) fun i j h => by
    by_contra hc; exact h (by simpa [Bernoulli.matrix, Edge] using hc)
  rwa [Fintype.card_fin, ← Eigenlists.multiplicity] at h

/-! ### The tree -/

/-- The event of the tree that corresponds to a fork. -/
def Twin (τ : Ω) (k : ℕ) : Prop := Side τ false k ∧ ∃ j₁ < τ ([], true), ∃ j₂ < τ ([], true), j₁ ≠ j₂ ∧
  (τ ([(true, j₁)], false) = 0 ∧ Alive τ (k+1) [(true, j₁)]) ∧ τ ([(true, j₂)], false) = 0 ∧ Alive τ (k+1) [(true, j₂)]

lemma twin_fork {i : Fin n} {τ : Ω} {ℓ : Word → Fin n} (h : Match (k+1) i ω τ ℓ) (t : Twin τ k) : Fork ω k i := by
  obtain ⟨⟨j, hj, a⟩, j₁, h₁, j₂, h₂, ne, g₁, g₂⟩ := t
  have good (j) (hj : j < τ ([], true)) (g : τ ([(true, j)], false) = 0 ∧ Alive τ (k+1) [(true, j)]) :
      Sole ω (ℓ [(true, j)]) i ∧ WalkAt (fun x y => Edge ω y x) (ℓ [(true, j)]) (k+1) := by
    have hw : [(true, j)] ∈ ball τ 1 := mem_snoc (w := []).2 ⟨nil_mem τ 0, hj⟩
    have nb (z) := h.neighbors _ (ball_mono τ (by omega : 1 ≤ k+1) hw) false z
    refine ⟨⟨?_, fun z hz => ?_⟩, ?_⟩
    · have := (nb i).2 (.inl ⟨rfl, [], (true, j), rfl, h.root⟩)
      simpa [arc, active] using! this
    · rcases (nb z).1 (by simpa [arc, active] using! hz) with ⟨-, u, a, e, rfl⟩ | ⟨c, hc, -⟩
      · have : u = [] := (snoc_eq (w := []).1 e).1.symm
        rw [this, h.root]
      · rw [g.1] at hc; exact absurd hc (Nat.not_lt_zero c)
    · simpa [arc, active] using! alive_match h (k+1) _ 1 hw (by omega) g.2
  refine ⟨⟨ℓ [(false, j)], ?_, ?_⟩, _, _, fun e => ne ?_, good j₁ h₁ g₁, good j₂ h₂ g₂⟩
  · have := (h.neighbors [] (nil_mem τ _) false (ℓ [(false, j)])).2 (.inr ⟨j, hj, rfl⟩)
    rw [h.root] at this
    simpa [arc] using! this
  · have := alive_match h k [(false, j)] 1 (mem_snoc (w := []).2 ⟨nil_mem τ 0, hj⟩) (by omega) a
    simpa [arc, active] using! this
  · have mem (j) (hj : j < τ ([], true)) : [(true, j)] ∈ (ball τ (k+1+1) : Set Word) :=
      ball_mono τ (by omega : 1 ≤ k+1+1) (mem_snoc (w := []).2 ⟨nil_mem τ 0, hj⟩)
    simpa using h.inj (mem j₁ h₁) (mem j₂ h₂) e

/-- The trees whose root is lost. -/
def lost (k : ℕ) : Set Ω := {τ | ¬ (Side τ false k ∧ Side τ true k)} ∪ {τ | Twin τ k}

lemma twin_measurable (k : ℕ) : MeasurableSet {τ | Twin τ k} := by
  have e : {τ | Twin τ k} = {τ | Side τ false k} ∩ ⋃ j₁ : ℕ, ⋃ j₂ : ℕ, {τ | j₁ < τ ([], true) ∧ j₂ < τ ([], true) ∧ j₁ ≠ j₂ ∧
      (τ ([(true, j₁)], false) = 0 ∧ Alive τ (k+1) [(true, j₁)]) ∧ τ ([(true, j₂)], false) = 0 ∧
        Alive τ (k+1) [(true, j₂)]} := by
    ext τ; simp only [Twin, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion]
    exact and_congr_right fun _ => ⟨fun ⟨a, ha, b, hb, r⟩ => ⟨a, b, ha, hb, r⟩, fun ⟨a, b, ha, hb, r⟩ => ⟨a, ha, b, hb, r⟩⟩
  have lt (j : ℕ) : MeasurableSet {τ : Ω | j < τ ([], true)} := measurableSet_lt measurable_const (measurable_pi_apply _)
  have z (j : ℕ) : MeasurableSet {τ : Ω | τ ([(true, j)], false) = 0} :=
    (measurable_pi_apply _) (measurableSet_singleton 0)
  rw [e]
  refine (side_measurable _ _).inter (.iUnion fun j₁ => .iUnion fun j₂ => ?_)
  exact ((lt j₁).inter ((lt j₂).inter ((MeasurableSet.const (j₁ ≠ j₂)).inter (((z j₁).inter
    (alive_meas (k+1) [(true, j₁)])).inter ((z j₂).inter (alive_meas (k+1) [(true, j₂)])))))).congr
      (Set.ext fun τ => Iff.rfl)

lemma lost_measurable (k : ℕ) : MeasurableSet (lost k) :=
  ((side_measurable _ _).inter (side_measurable _ _)).compl.union (twin_measurable k)

lemma alive_pred {τ : Ω} : ∀ {k : ℕ} {w : Word}, Alive τ (k+1) w → Alive τ k w
  | 0, _, _ => trivial
  | _+1, _, ⟨j, hj, h⟩ => ⟨j, hj, alive_pred h⟩

/-- The probability of a lost root. -/
lemma lost_prob (hd : 0 ≤ d) (k : ℕ) :
    (law d).real (lost k) = 1 - survival d (k+1)^2 + (law d).real {τ | Twin τ k} := by
  rw [lost, measureReal_union ?_ (twin_measurable k)]
  · congr 1
    rw [← both_prob hd]
    exact probReal_compl_eq_one_sub ((side_measurable _ _).inter (side_measurable _ _))
  · rw [Set.disjoint_left]
    rintro τ h ⟨a, j, hj, -, -, -, ⟨-, b⟩, -⟩
    exact h ⟨a, j, hj, alive_pred b⟩

/-- **The mean number of zero eigenvalues and of unpacked vertices.** -/
lemma mean_lower (hd : 1 < d) (k : ℕ) {c : ℝ} (hc : c < (law d).real (lost k)) :
    ∀ᶠ n in atTop, c ≤ 1 - (∫ ω, (packing (Edge ω) : ℝ) ∂Bernoulli.law d n)/n := by
  classical
  filter_upwards [local_fatou hd (k+1) (lost_measurable k) (fun n i => {ω | Lost ω k i}) (fun n i τ hτ ω hω => by
      obtain ⟨ℓ, h, -⟩ := hω
      rcases hτ with a | t
      · exact .inl fun core => a ⟨match_out h k (by omega) core.1, match_in h k (by omega) core.2⟩
      · exact .inr (twin_fork h t)) hc, eventually_gt_atTop 0] with n h hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have e (ω : Bernoulli.Ω n) : (#{i | Lost ω k i} : ℝ) = ∑ i, ({ω | Lost ω k i} : Set (Bernoulli.Ω n)).indicator 1 ω := by
    simp [Finset.sum_boole, Set.indicator_apply]
  have sum : n * c ≤ ∫ ω, (#{i | Lost ω k i} : ℝ) ∂Bernoulli.law d n := by
    simp only [e]
    rw [integral_finsetSum _ fun _ _ => .of_finite]
    simp only [integral_indicator_one (Set.to_countable _).measurableSet]
    simpa using Finset.card_nsmul_le_sum univ _ c fun i _ => h i
  have le : (∫ ω, (#{i | Lost ω k i} : ℝ) ∂Bernoulli.law d n) + ∫ ω, (packing (Edge ω) : ℝ) ∂Bernoulli.law d n ≤ n := by
    rw [← integral_add .of_finite .of_finite]
    refine (integral_mono .of_finite (integrable_const (n:ℝ)) fun ω => ?_).trans (by simp)
    exact_mod_cast lost_le ω k
  rw [le_sub_comm, div_le_iff₀ hn']
  linarith

end SparseLaw.Agenda
