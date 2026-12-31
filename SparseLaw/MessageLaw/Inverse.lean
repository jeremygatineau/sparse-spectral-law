module

public import SparseLaw.MessageLaw.Neighborhood
public import SparseLaw.MessageLaw.Change

@[expose] public section


/-! # The two-marginal inverse estimate at a common tolerance -/

noncomputable section
namespace SparseLaw.MessageLaw
namespace Control

variable {D : Bounds} {H m δ q : ℝ} {n : ℕ} {L : ListParams n} {P S U : FiniteLaw}
  {X Y : Marks n} (C : Control D H m)

/-- A tolerance valid simultaneously for all pairs of intermediate laws. -/
def Admissible (δ : ℝ) : Prop :=
  ∀ {n : ℕ} {q : ℝ} {L : ListParams n} {P S U : FiniteLaw}, Center D q L P δ →
    D.Input S → D.Input U → disc (base L P) S ≤ δ → disc (base L P) U ≤ δ →
    Subinvariant D.d q C.ε P S U

theorem admissible : ∃ δ : ℝ, 0 < δ ∧ C.Admissible δ := by
  obtain ⟨δ,hδ,step⟩ := D.subinvariant C.εpos
  refine ⟨δ,hδ,?_⟩
  intro n q L P S U R hs hu ds du
  exact step L R.degree ⟨R.low,R.high,R.mark,hs,hu⟩ R.input ds du R.residual

theorem fourth_near (a : C.Admissible δ) (R : Center D q L P δ)
    (hx : Near D H m L P δ X) (hy : Near D H m L P δ Y)
    (s t : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∀ z, 0 ≤ z → K₂ D.d q (X.mix L P s hs) (Y.mix L P t ht) (C.w P) z ≤ C.ρ * C.w P z := by
  obtain ⟨i,_,d⟩ := hx.path s hs
  obtain ⟨j,_,e⟩ := hy.path t ht
  exact C.fourth ⟨R.low,R.high,R.mark,i,j⟩ (a R i j d e)

private lemma cancel {A B : FiniteLaw} (h : A.E id = B.E id) (P : FiniteLaw)
    (F G : Jet) (c : ℝ) :
    action A P (F.sub (Jet.plain.scale c)) - action B P (G.sub (Jet.plain.scale c)) =
      action A P F - action B P G := by
  simp only [action, Jet.sub, Jet.scale, Jet.plain, FiniteLaw.sub, FiniteLaw.mul, h]
  ring

theorem inverse_of_admissible (a : C.Admissible δ) :
    ∃ A : ℝ, 0 < A ∧ ∀ {n : ℕ} {q : ℝ} {L : ListParams n} {P : FiniteLaw}
      (R : Center D q L P δ) {X Y : Marks n}, Near D H m L P δ X → Near D H m L P δ Y →
      (X.law L).E id = (Y.law L).E id →
      let hq := D.lp.trans_le R.low
      disc (X.law L) P + disc (Y.law L) P ≤ A * (err L q hq X Y + err L q hq Y X +
        disc (update q hq (base L P) (base L P)) P + 1/n) := by
  obtain ⟨B,hB,step⟩ := one_list_change D.d D.l D.M C.hi D.hd D.lp D.Mp C.hipos
  have hlo := C.lopos
  have hhi := C.hipos
  have hr := sub_pos.mpr C.ρlt
  refine ⟨C.lo⁻¹ * (2*C.hi + 2*B) / (1-C.ρ), by positivity, ?_⟩
  intro n q L P R X Y hx hy mean hq
  let T := update q hq
  let O := base L P
  let I := X.input L
  let J := Y.input L
  let E := err L q hq X Y + err L q hq Y X + disc (T O O) P + 1/n
  refine ((C.envelope R.mark).two_marginal (R := (2*C.hi + 2*B)*E)
    C.ρpos C.ρlt ?_).trans (le_of_eq ?_)
  · intro F G hf hg
    have f := C.bound R.mark hf
    have g := C.bound R.mark hg
    have j : D.Input J ∧ Large H m J ∧ disc O J ≤ δ := by
      simpa only [J,O,base,Marks.input,Marks.mix,ListParams.blend_one] using hy.path 1 ⟨zero_le_one,le_rfl⟩
    have o : D.Input O ∧ Large H m O ∧ disc O O ≤ δ := by
      simpa only [O,base,Marks.mix,ListParams.blend_zero] using hx.path 0 ⟨le_rfl,zero_le_one⟩
    obtain ⟨s,hs,ex⟩ := step L R.degree R.width q hq R.low P J X.X X.nn
      R.mark.second j.1.second hx.second F G f g
    obtain ⟨t,ht,ey⟩ := step L R.degree R.width q hq R.low P O Y.X Y.nn
      R.mark.second o.1.second hy.second G F g f
    obtain ⟨is,ls,ds⟩ := hx.path s hs
    obtain ⟨it,lt,dt⟩ := hy.path t ht
    have cx := C.response ⟨R.low,R.high,R.mark,is,j.1⟩ (a R is j.1 ds j.2.2)
      ls j.2.1 F G true hf hg
    have cy := C.response ⟨R.low,R.high,R.mark,it,o.1⟩ (a R it o.1 dt o.2.2)
      lt o.2.1 G F false hg hf
    refine ⟨_,_,cx,cy,?_⟩
    dsimp only at ex ey
    simp only [Bool.false_eq_true, ↓reduceIte]
    simp only [R.degree] at ex ey
    rw [cancel mean]
    have fx := action_le (P := X.law L) (Q := T I J) C.hipos f
    have gy := action_le (P := Y.law L) (Q := T J I) C.hipos g
    have fo := action_le (P := T O O) (Q := P) C.hipos f
    have go := action_le (P := T O O) (Q := P) C.hipos g
    change |action (T I J) (T O J) F - action (T J I) (T J O) G -
      action (X.law L) P (MessageLaw.response D.d q D.dp hq (X.mix L P s hs) J F G)| ≤ B/n at ex
    change |action (T J O) (T O O) G - action (T O J) (T O O) F -
      action (Y.law L) P (MessageLaw.response D.d q D.dp hq (Y.mix L P t ht) O G F)| ≤ B/n at ey
    have bound : C.hi * disc (X.law L) (T I J) + C.hi * disc (Y.law L) (T J I) +
        2 * C.hi * disc (T O O) P + 2 * (B/n) ≤ (2*C.hi + 2*B)*E := by
      change _ ≤ (2*C.hi + 2*B)*(disc (X.law L) (T I J) + disc (Y.law L) (T J I) +
        disc (T O O) P + 1/n)
      rw [div_eq_mul_inv, one_div]
      have x := disc_nonneg (X.law L) (T I J)
      have y := disc_nonneg (Y.law L) (T J I)
      have z := disc_nonneg (T O O) P
      nlinarith [mul_nonneg hB.le (add_nonneg (add_nonneg x y) z),
        mul_nonneg hhi.le (show 0 ≤ (n:ℝ)⁻¹ by positivity)]
    apply le_trans _ bound
    simp only [action, abs_le] at ex ey fx gy fo go ⊢
    constructor <;> linarith only [ex,ey,fx,gy,fo,go]
  · unfold E T O
    ring

include C in
theorem inverse :
    ∃ δ A : ℝ, 0 < δ ∧ 0 < A ∧ ∀ {n : ℕ} {q : ℝ} {L : ListParams n} {P : FiniteLaw}
      (R : Center D q L P δ) {X Y : Marks n}, Near D H m L P δ X → Near D H m L P δ Y →
      (X.law L).E id = (Y.law L).E id →
      let hq := D.lp.trans_le R.low
      disc (X.law L) P + disc (Y.law L) P ≤ A * (err L q hq X Y + err L q hq Y X +
        disc (update q hq (base L P) (base L P)) P + 1/n) := by
  obtain ⟨δ,hδ,a⟩ := C.admissible
  obtain ⟨A,hA,e⟩ := C.inverse_of_admissible a
  exact ⟨δ,A,hδ,hA,e⟩

end Control
end SparseLaw.MessageLaw
