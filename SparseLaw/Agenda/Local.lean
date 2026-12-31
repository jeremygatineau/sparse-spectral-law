module

public import SparseLaw.Agenda.Branching
public import SparseLaw.CycleWitness
public import NeighborhoodMass
public import GreenTransfer
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # From the Poisson tree to walks in the graph

Coste and Zhu compute the probability of `finiteEvent m i τ`, that the vertex i of the graph on n vertices has the
neighbourhood of radius m of the tree τ, and its limit (`mass_eq`, `mass_limit`). By Fatou's lemma an event of the graph
that holds whenever the neighbourhood lies in a set A of trees has at least the probability of A in the limit
(`local_fatou`).

If i has a walk of m + 1 steps in the graph and the neighbourhood of τ, then τ has such a walk (`match_out`, `match_in`).
So every tree without a walk on one of its sides excludes one in the graph. -/
noncomputable section
open MeasureTheory Filter Topology
open SpectralEdge SpectralEdge.TreeSpace SpectralEdge.Neighborhood
namespace SparseLaw.Agenda

variable {d : ℝ} {n m : ℕ} {i : Fin n} {ω : Bernoulli.Ω n} {τ : Ω} {ℓ : Word → Fin n}

/-- The edges of the graph. -/
def Edge (ω : Bernoulli.Ω n) (x y : Fin n) : Prop := ω (x, y) = true

/-- A walk in the graph along the active direction lifts to the tree. -/
lemma match_alive (h : Match m i ω τ ℓ) (k : ℕ) : ∀ (w : Word) (j : ℕ), w ∈ ball τ j → j + k ≤ m + 1 →
    WalkAt (fun x y => ω (arc w true x y) = true) (ℓ w) k → Alive τ k w := by
  induction k with
  | zero => exact fun _ _ _ _ _ => trivial
  | succ k ih =>
    rintro w j hw hj ⟨y, e, walk⟩
    rcases (h.neighbors w (ball_mono τ (by omega) hw) true y).1 e with p | ⟨c, hc, rfl⟩
    · exact absurd p.1 (by decide)
    refine ⟨c, hc, ih _ (j+1) (mem_snoc.2 ⟨hw, hc⟩) (by omega) ?_⟩
    simpa [arc, active_snoc] using walk

private lemma root_child (h : Match m i ω τ ℓ) {b : Bool} {y : Fin n} (e : ω (arc [] b i y) = true) :
    ∃ j < τ ([], b), ℓ [(b, j)] = y := by
  rcases (h.neighbors [] (nil_mem τ m) b y).1 (by rwa [h.root]) with ⟨-, u, a, e, -⟩ | h
  · simp at e
  · exact h

lemma match_out (h : Match m i ω τ ℓ) (k : ℕ) (hk : k ≤ m) (walk : WalkAt (Edge ω) i (k+1)) : Side τ false k := by
  obtain ⟨y, e, walk⟩ := walk
  obtain ⟨j, hj, rfl⟩ := root_child h (b := false) (y := y) (by simpa [arc] using! e)
  refine ⟨j, hj, match_alive h k _ 1 (mem_snoc (w := []).2 ⟨nil_mem τ 0, hj⟩) (by omega) ?_⟩
  simpa [arc, active] using! walk

lemma match_in (h : Match m i ω τ ℓ) (k : ℕ) (hk : k ≤ m) (walk : WalkAt (fun x y => Edge ω y x) i (k+1)) :
    Side τ true k := by
  obtain ⟨y, e, walk⟩ := walk
  obtain ⟨j, hj, rfl⟩ := root_child h (b := true) (y := y) (by simpa [arc] using! e)
  refine ⟨j, hj, match_alive h k _ 1 (mem_snoc (w := []).2 ⟨nil_mem τ 0, hj⟩) (by omega) ?_⟩
  simpa [arc, active] using! walk

/-- Conversely a walk in the tree is a walk in the graph. -/
lemma alive_match (h : Match m i ω τ ℓ) (k : ℕ) : ∀ (w : Word) (j : ℕ), w ∈ ball τ j → j + k ≤ m + 1 →
    Alive τ k w → WalkAt (fun x y => ω (arc w true x y) = true) (ℓ w) k := by
  induction k with
  | zero => exact fun _ _ _ _ _ => trivial
  | succ k ih =>
    rintro w j hw hj ⟨c, hc, a⟩
    refine ⟨_, (h.neighbors w (ball_mono τ (by omega) hw) true _).2 (.inr ⟨c, hc, rfl⟩), ?_⟩
    simpa [arc, active_snoc] using ih _ (j+1) (mem_snoc.2 ⟨hw, hc⟩) (by omega) a

/-- **Fatou's lemma for neighbourhoods.** -/
theorem local_fatou (hd : 1 < d) (m : ℕ) {A : Set Ω} (mA : MeasurableSet A) (B : ∀ n, Fin n → Set (Bernoulli.Ω n))
    (h : ∀ n i τ, τ ∈ A → finiteEvent m i τ ⊆ B n i) {c : ℝ} (hc : c < (law d).real A) :
    ∀ᶠ n in atTop, ∀ i : Fin n, c ≤ (Bernoulli.law d n).real (B n i) := by
  have hd0 := (zero_lt_one.trans hd).le
  let g (n : ℕ) (τ : Ω) : ℝ := mass d m τ n / max ((law d).real (cylinder m τ)) (mass d m τ n)
  have eg (n : ℕ) (i : Fin n) (τ : Ω) : (localTest d (cylinder_pos hd) m n i).mass τ = g n τ := by
    simp only [LocalTests.Test.mass, LocalTests.Test.den, localTest, mass_eq, g]
  have below (n : ℕ) (i : Fin n) : ∫ τ in A, g n τ ∂law d ≤ (Bernoulli.law d n).real (B n i) := by
    let T := localTest d (cylinder_pos hd) m n i
    have mB : MeasurableSet (B n i) := (Set.to_countable _).measurableSet
    obtain ⟨int, eq⟩ := T.fold ((B n i).indicator fun _ => 1)
    calc ∫ τ in A, g n τ ∂law d = ∫ τ in A, ∫ ω, (B n i).indicator (fun _ => (1:ℝ)) ω * T.K ω τ ∂Bernoulli.law d n ∂law d := by
          refine setIntegral_congr_fun mA fun τ hτ => ?_
          rw [← eg n i, ← T.row]
          refine integral_congr_ae (.of_forall fun ω => ?_)
          by_cases hω : ω ∈ finiteEvent m i τ
          · simp [Set.indicator_of_mem (h n i τ hτ hω)]
          · have : T.K ω τ = 0 := Set.indicator_of_notMem hω _
            simp [this]
      _ ≤ ∫ τ, ∫ ω, (B n i).indicator (fun _ => (1:ℝ)) ω * T.K ω τ ∂Bernoulli.law d n ∂law d := by
          refine setIntegral_le_integral int (.of_forall fun τ => integral_nonneg fun ω => ?_)
          exact mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _) (T.nonneg ω τ)
      _ = ∫ ω, (B n i).indicator (fun _ => (1:ℝ)) ω * ∫ τ, T.K ω τ ∂law d ∂Bernoulli.law d n := eq
      _ ≤ ∫ ω, (B n i).indicator (fun _ => (1:ℝ)) ω ∂Bernoulli.law d n := by
          refine integral_mono .of_finite .of_finite fun ω => ?_
          exact mul_le_of_le_one_right (Set.indicator_nonneg (fun _ _ => zero_le_one) _) (T.column ω).2
      _ = _ := by rw [integral_indicator_const _ mB, smul_eq_mul, mul_one]
  have lim : Tendsto (fun n => ∫ τ in A, g (n+1) τ ∂law d) atTop (𝓝 ((law d).real A)) := by
    have e : (law d).real A = ∫ _ in A, (1:ℝ) ∂law d := by simp
    rw [e]
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun n => ?_) (integrable_const _) (fun n => ?_) ?_
    · rw [← show _ = g (n+1) from funext (eg (n+1) 0)]
      exact (LocalTests.Test.int_mass _).aestronglyMeasurable.restrict
    · refine .of_forall fun τ => ?_
      rw [← eg (n+1) 0, Real.norm_of_nonneg (LocalTests.Test.mass_bounds _ τ).1]
      exact (LocalTests.Test.mass_bounds _ τ).2
    · refine .of_forall fun τ => ?_
      have p := cylinder_pos hd m τ
      have l := (mass_limit hd0 m τ).comp (tendsto_add_atTop_nat 1)
      have q := l.div (tendsto_const_nhds.max l) ((max_self ((law d).real (cylinder m τ))).symm ▸ p.ne')
      rwa [max_self, div_self p.ne'] at q
  have ev := lim.eventually_const_lt hc
  obtain ⟨N, hN⟩ := eventually_atTop.1 ev
  filter_upwards [eventually_ge_atTop (N+1)] with n hn i
  obtain ⟨k, rfl⟩ : ∃ k, n = k+1 := ⟨n-1, by omega⟩
  exact (hN k (by omega)).le.trans (below _ i)

end SparseLaw.Agenda
