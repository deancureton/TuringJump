module

public import TuringJump.Coding.Clocks.DensePullback
public import TuringJump.Coding.Binary.FactorRequirements

/-! Ordinary binary requirements for the four independently refinable factors
of a right-associated classical join. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Coding.ClockRectangle
open Forcing BinaryGeneric CohenInsertion

/-- The four factors of the same right-associated join used by the image bound. -/
def factors (G : Set ℕ) : Reals :=
  ![evenPart G, evenPart (oddPart G),
    evenPart (oddPart (oddPart G)), oddPart (oddPart (oddPart G))]

def factorWords (w : List Bool) : Condition :=
  ![evenWord w, evenWord (oddWord w), evenWord (oddWord (oddWord w)),
    oddWord (oddWord (oddWord w))]

def joinFactors (H : Reals) : Set ℕ := setJoin (H 0) (setJoin (H 1) (setJoin (H 2) (H 3)))

theorem joinFactors_factors (G : Set ℕ) : joinFactors (factors G) = G := by
  change setJoin (evenPart G) (setJoin (evenPart (oddPart G))
    (setJoin (evenPart (oddPart (oddPart G))) (oddPart (oddPart (oddPart G))))) = G
  rw [setJoin_evenPart_oddPart,setJoin_evenPart_oddPart,setJoin_evenPart_oddPart]

@[simp] theorem factors_joinFactors (H : Reals) : factors (joinFactors H) = H := by
  funext i
  fin_cases i <;> simp [factors,joinFactors,evenPart_join,oddPart_join]

theorem factorWords_prefix {w v : List Bool} (h : w <+: v) :
    Extends (factorWords w) (factorWords v) := by
  intro i
  fin_cases i <;> dsimp only [factorWords,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three]
  · exact evenWord_prefix h
  · exact evenWord_prefix (oddWord_prefix h)
  · exact evenWord_prefix (oddWord_prefix (oddWord_prefix h))
  · exact oddWord_prefix (oddWord_prefix (oddWord_prefix h))

/-- Projection of an actual prefix realizes its four finite factors. -/
theorem realizes_factorWords (G : Set ℕ) (n : ℕ) :
    Realizes (factorWords (realPrefix (setReal G) n)) (factors G) := by
  intro i
  fin_cases i <;> dsimp only [factorWords,factors,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three] <;> simp <;>
    exact realPrefix_initialSegment _ _

private theorem initialSegment_join {w : List Bool} {X M : Set ℕ}
    (he : InitialSegment (evenWord w) (setReal X))
    (ho : InitialSegment (oddWord w) (setReal M)) :
    InitialSegment w (setReal (setJoin X M)) := by
  intro j hj
  rcases Nat.even_or_odd j with hj' | hj'
  · obtain ⟨i,rfl⟩ := hj'
    have hi : i < (evenWord w).length := by simp; omega
    have hh := he i hi
    have hb := evenWord_getD w (by simpa using hi)
    simp only [wordBits, List.getD_eq_getElem _ false hi,
      List.getD_eq_getElem _ false (by omega : 2*i < w.length)] at hb
    have heq : setReal (setJoin X M) (2*i) = setReal X i := by
      have h : 2*i = Nat.bit false i := by simp [Nat.two_mul]
      rw [h]
      simp [setReal,setJoin]
    simpa only [Nat.two_mul] using hb.symm.trans (hh.trans heq.symm)
  · obtain ⟨i,rfl⟩ := hj'
    have hi : i < (oddWord w).length := by simp; omega
    have hh := ho i hi
    have hb := oddWord_getD w (by simpa using hi)
    simp only [wordBits, List.getD_eq_getElem _ false hi,
      List.getD_eq_getElem _ false (by omega : 2*i+1 < w.length)] at hb
    have heq : setReal (setJoin X M) (2*i+1) = setReal M i := by
      change setReal (setJoin X M) (Nat.bit true i) = _
      simp [setReal,setJoin]
    exact hb.symm.trans (hh.trans heq.symm)

theorem initialSegment_joinFactors {w : List Bool} {H : Reals}
    (h : Realizes (factorWords w) H) : InitialSegment w (setReal (joinFactors H)) := by
  apply initialSegment_join (h 0)
  apply initialSegment_join (h 1)
  exact initialSegment_join (h 2) (h 3)

/-- Every finite rectangle extension is covered by an ordinary word extension.
Only coverage is needed: extra harmless bits in the other factors are allowed. -/
theorem exists_factorWords_extension (w : List Bool) (p : Condition)
    (hp : Extends (factorWords w) p) :
    ∃ v : List Bool, w <+: v ∧ Extends p (factorWords v) := by
  let H : Reals := fun i => prefixSet (p i)
  let G := joinFactors H
  let N := 8 * ((p 0).length + (p 1).length + (p 2).length + (p 3).length + w.length)
  have hH : Realizes p H := fun i => prefixSet_initialSegment (p i)
  have hw : InitialSegment w (setReal G) :=
    initialSegment_joinFactors (realizes_of_extends hp hH)
  have hN : w.length ≤ N := by dsimp [N]; omega
  refine ⟨realPrefix (setReal G) N,hw.prefix_realPrefix hN,?_⟩
  have hproj := realizes_factorWords G N
  have hfac : factors G = H := factors_joinFactors H
  rw [hfac] at hproj
  intro i
  have hlen : (p i).length ≤ (factorWords (realPrefix (setReal G) N) i).length := by
    fin_cases i <;> simp [factorWords,N] <;> omega
  apply List.prefix_iff_getElem.mpr
  refine ⟨hlen,?_⟩
  intro j hj
  exact (hH i j hj).trans (hproj i j (hj.trans_le hlen)).symm

/-- Upward closure avoids imposing equal lengths on the four factors. -/
def binaryPullback (R : Set Condition) : Set (List Bool) :=
  {w | ∃ p ∈ R, Extends p (factorWords w)}

theorem binaryPullback_dense {R : Set Condition} (hd : Dense R) :
    BinaryGeneric.Dense (binaryPullback R) := by
  intro w
  obtain ⟨p,hwp,hp⟩ := hd (factorWords w)
  obtain ⟨v,hwv,hpv⟩ := exists_factorWords_extension w p hwp
  exact ⟨v,hwv,p,hp,hpv⟩

theorem binaryPullback_open (R : Set Condition) : BinaryGeneric.Open (binaryPullback R) := by
  intro w v hwv
  rintro ⟨p,hp,hpw⟩
  exact ⟨p,hp,fun i => (hpw i).trans (factorWords_prefix hwv i)⟩

theorem meets_binaryPullback {R : Set Condition} {G : Set ℕ}
    (h : BinaryGeneric.Meets G (binaryPullback R)) : Meets (factors G) R := by
  obtain ⟨n,p,hp,hpwords⟩ := h
  exact ⟨p,hp,realizes_of_extends hpwords (realizes_factorWords G n)⟩

/-- The source genericity requirements are ordinary binary dense/open sets. -/
def binaryRequirements (Q D : ℕ → Set (List Bool)) (output : Reals → Set ℕ)
    (n : ℕ) : Set (List Bool) := binaryPullback (requirements Q D output n)

/-- Construct actual ordinary generic inputs above every word, and transport every meeting input.
Density remains conditional on the displayed forcing input. -/
theorem exists_binary_generic_transport_of_forcing (Q D : ℕ → Set (List Bool))
    (output : Reals → Set ℕ)
    (hq : ∀ n, BinaryGeneric.Dense (Q n)) (hoq : ∀ n, BinaryGeneric.Open (Q n))
    (hod : ∀ n, BinaryGeneric.Open (D n))
    (hforce : ∀ n (p : Condition), ∃ q : Condition, Extends p q ∧
      ∃ u ∈ D n, ∀ H, Good Q H → Realizes q H → InitialSegment u (setReal (output H))) :
    (∀ n, BinaryGeneric.Dense (binaryRequirements Q D output n) ∧
      BinaryGeneric.Open (binaryRequirements Q D output n)) ∧
      (∀ w : List Bool, ∃ G : Set ℕ, InitialSegment w (setReal G) ∧
        ∀ n, BinaryGeneric.Meets G (binaryRequirements Q D output n)) ∧
      ∀ G : Set ℕ, (∀ n, BinaryGeneric.Meets G (binaryRequirements Q D output n)) →
        Good Q (factors G) ∧ ∀ n, BinaryGeneric.Meets (output (factors G)) (D n) := by
  obtain ⟨hr,_,htransport⟩ :=
    exists_generic_transport_of_forcing Q D output hq hoq hod hforce
  have hd n : BinaryGeneric.Dense (binaryRequirements Q D output n) :=
    binaryPullback_dense (hr n).1
  have ho n : BinaryGeneric.Open (binaryRequirements Q D output n) := binaryPullback_open _
  exact ⟨fun n => ⟨hd n,ho n⟩,
    fun w => BinaryGeneric.exists_generic_extending w _ hd ho,
    fun G hG => htransport (factors G) (fun n => meets_binaryPullback (hG n))⟩

end TuringJump.Coding.ClockRectangle
