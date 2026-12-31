module

public import SparseLaw.Slope.PoissonAssignedBound

@[expose] public section


/-! # Summation over all assignments with rank-independent signed readings -/
open Real
noncomputable section
namespace SparseLaw.Slope.LogInsert.Inward
open Weak

abbrev Ranked := LogPair × ℕ
def order (ps : List Ranked) := (ps.map (fun p => p.2+2)).sum
def size (ps : List Ranked) := (ps.map (fun p => ‖p.1.delta p.2‖)).prod

lemma rank_eq (ps : List Slot) : ranks (positions ps) = order (ps.map Prod.snd) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    unfold order ranks at *
    simp only [positions,List.map_append,List.map_cons,List.map_nil,List.sum_append,
      List.sum_cons,List.sum_nil,zero_add,ih,add_comm]

lemma size_eq (ps : List Slot) : norms (positions ps) = size (ps.map Prod.snd) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    unfold size norms at *
    simp only [positions,List.map_append,List.map_cons,List.map_nil,List.prod_append,
      List.prod_cons,List.prod_nil,one_mul,ih,mul_comm]

def choices : List Ranked → (List Slot → ℝ) → ℝ
  | [], F => F []
  | p::ps, F => choices ps (fun a => F ((true,p)::a)) + choices ps (fun a => F ((false,p)::a))

theorem choices_bound {M : ℝ} (ps : List Ranked) (F : List Slot → ℝ)
    (h : ∀ a, a.map Prod.snd = ps → |F a| ≤ M) :
    |choices ps F| ≤ 2^ps.length*M := by
  induction ps generalizing F with
  | nil => simpa [choices] using h [] rfl
  | cons p ps ih =>
    rw [choices,List.length_cons,pow_succ]
    refine (abs_add_le _ _).trans ((add_le_add (ih _ ?_) (ih _ ?_)).trans_eq (by ring))
    · exact fun a e => h _ (by simp [e])
    exact fun a e => h _ (by simp [e])

def reset (p : Slot) : Slot := (p.1,p.2.1,0)

lemma reset_eq (ps : List Slot) (d : ℝ) (F : Sums → ℝ) :
    applySlots d F (ps.map reset) = applySlots d F ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    funext z
    simp only [List.map_cons,applySlots,reset,ih]

def sumSides (ps : List LogPair) (F : List Slot → ℝ) :=
  choices (ps.map (fun p => (p,0))) F

lemma choices_eq (ps : List Ranked) (F : List Slot → ℝ) :
    sumSides (ps.map Prod.fst) F = choices ps (fun a => F (a.map reset)) := by
  induction ps generalizing F with
  | nil => rfl
  | cons p ps ih =>
    simp only [sumSides,List.map_cons,choices] at *
    rw [ih,ih]
    rfl

end SparseLaw.Slope.LogInsert.Inward
