module

public import TuringJump.Coding.Arithmetic.Recognition

/-! # Square pairing from recognized arithmetic graphs -/

@[expose] public section
namespace TuringJump.Coding

/-- Literal square pairing. The four domain witnesses are a successor, an
additive difference, a square, and a partial sum. No pairing code is assumed. -/
def PairingGraph (domain : RelationCode 1) (successor : RelationCode 2)
    (add mul : RelationCode 3) (x y z : ClassicalDegree) : Prop :=
  decodedUnary domain x ∧ decodedUnary domain y ∧ decodedUnary domain z ∧
  ∃ w : Fin 4 → ClassicalDegree, (∀ i, decodedUnary domain (w i)) ∧
    ((decodedBinary successor x (w 0) ∧ decodedTernary add (w 0) (w 1) y ∧
      decodedTernary mul y y (w 2) ∧ decodedTernary add (w 2) x z) ∨
     (decodedTernary add y (w 1) x ∧ decodedTernary mul x x (w 2) ∧
      decodedTernary add (w 2) x (w 3) ∧ decodedTernary add (w 3) y z))

/-- Exact square-pairing semantics for any standard arithmetic presentation. -/
theorem pairingGraph_iff (domain : RelationCode 1) (successor : RelationCode 2)
    (add mul : RelationCode 3) (e : ℕ ≃ DecodedDomain domain)
    (hs : ∀ m n, decodedBinary successor (e m).1 (e n).1 ↔ n = m+1)
    (ha : ∀ m n k, decodedTernary add (e m).1 (e n).1 (e k).1 ↔ k = m+n)
    (hm : ∀ m n k, decodedTernary mul (e m).1 (e n).1 (e k).1 ↔ k = m*n)
    (a b c : ℕ) : PairingGraph domain successor add mul (e a).1 (e b).1 (e c).1 ↔
      c = Nat.pair a b := by
  constructor
  · rintro ⟨_,_,_,w,hw,h⟩
    let n : Fin 4 → ℕ := fun i => e.symm ⟨w i,hw i⟩
    have hn (i) : (e (n i)).1 = w i := congrArg Subtype.val (e.apply_symm_apply _)
    simp only [← hn, hs, ha, hm] at h
    rcases h with ⟨h0,h1,h2,h3⟩ | ⟨h1,h2,h3,h4⟩
    · have hab : a < b := by omega
      simp only [Nat.pair, ite_eq_left hab]
      omega
    · have hab : ¬ a < b := by omega
      simp only [Nat.pair, ite_eq_right hab]
      omega
  · intro hc
    refine ⟨(e a).2,(e b).2,(e c).2,?_⟩
    by_cases hab : a < b
    · refine ⟨fun i => (e (![a+1,b-(a+1),b*b,0] i)).1,fun i => (e _).2,Or.inl ?_⟩
      change decodedBinary successor (e a).1 (e (a+1)).1 ∧
        decodedTernary add (e (a+1)).1 (e (b-(a+1))).1 (e b).1 ∧
        decodedTernary mul (e b).1 (e b).1 (e (b*b)).1 ∧
        decodedTernary add (e (b*b)).1 (e a).1 (e c).1
      rw [hs,ha,hm,ha]
      exact ⟨rfl,by omega,rfl,by simpa only [Nat.pair, ite_eq_left hab] using hc⟩
    · refine ⟨fun i => (e (![0,a-b,a*a,a*a+a] i)).1,fun i => (e _).2,Or.inr ?_⟩
      change decodedTernary add (e b).1 (e (a-b)).1 (e a).1 ∧
        decodedTernary mul (e a).1 (e a).1 (e (a*a)).1 ∧
        decodedTernary add (e (a*a)).1 (e a).1 (e (a*a+a)).1 ∧
        decodedTernary add (e (a*a+a)).1 (e b).1 (e c).1
      rw [ha,hm,ha,ha]
      exact ⟨by omega,rfl,rfl,by simpa only [Nat.pair, ite_eq_right hab] using hc⟩


end TuringJump.Coding
