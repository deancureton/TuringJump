module

import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fin.VecNotation
public import TuringJump.Coding.Clocks.SteeringTail

/-! The first alternating-clock boundary beyond the two fixed initial tables.
The boundary is constructed from actual total clocks; no undecided-stage witness
is assumed. -/

@[expose] public section
namespace TuringJump.Coding
open Forcing BinaryGeneric

/-- The first input outside the two fixed tables exists because the alternating
sequence grows above the identity. All its preceding values, including the
boundary input itself, are determined by those tables. -/
theorem exists_alternatingClock_boundary (f₀ f₁ : ℕ → ℕ) (n₀ n₁ : ℕ)
    (h₀ : ∀ n, n < f₀ n) (h₁ : ∀ n, n < f₁ n) :
    ∃ j : ℕ,
      (bif j.bodd then n₁ else n₀) ≤ alternatingClock f₀ f₁ j ∧
      (∀ i < j, alternatingClock f₀ f₁ i < (bif i.bodd then n₁ else n₀)) ∧
      ∀ g₀ g₁ : ℕ → ℕ,
        (∀ i < n₀, g₀ i = f₀ i) → (∀ i < n₁, g₁ i = f₁ i) →
        ∀ i ≤ j, alternatingClock g₀ g₁ i = alternatingClock f₀ f₁ i := by
  classical
  let m := alternatingClock f₀ f₁
  have hex : ∃ j, (bif j.bodd then n₁ else n₀) ≤ m j := by
    refine ⟨max n₀ n₁, ?_⟩
    have hm := (strictMono_alternatingClock h₀ h₁).id_le (max n₀ n₁)
    change max n₀ n₁ ≤ m (max n₀ n₁) at hm
    have hn₀ := Nat.le_max_left n₀ n₁
    have hn₁ := Nat.le_max_right n₀ n₁
    cases (max n₀ n₁).bodd <;> exact le_trans (by assumption) hm
  let j := Nat.find hex
  have hsmall (i : ℕ) (hi : i < j) : m i < (bif i.bodd then n₁ else n₀) :=
    Nat.lt_of_not_ge (Nat.find_min hex hi)
  refine ⟨j, Nat.find_spec hex, hsmall, ?_⟩
  intro g₀ g₁ hg₀ hg₁ i hi
  induction i with
  | zero => rfl
  | succ i ih =>
    have he := ih (by omega)
    have hb := hsmall i (by omega)
    simp only [alternatingClock, he]
    cases hp : i.bodd
    · simp only [hp] at hb ⊢
      exact hg₀ _ hb
    · simp only [hp] at hb ⊢
      exact hg₁ _ hb

/-- Two actual local growth refinements yield a common decided alternating
prefix ending at an input beyond the active clock's unbounded index. -/
theorem exists_clock_boundary_cylinders
    (Q : ℕ → Set (List Bool)) (hd : ∀ n, Dense (Q n)) (ho : ∀ n, Open (Q n))
    (F : Set ℕ → ℕ → ℕ)
    (habove : ∀ H, (∀ k, Meets H (Q k)) → ∀ n, n < F H n)
    (hgrowth : ∀ w : List Bool,
      ∃ (n : ℕ) (v : List Bool) (a : ℕ → ℕ), w <+: v ∧
        (∀ H : Set ℕ, (∀ k, Meets H (Q k)) → InitialSegment v (setReal H) →
          ∀ i < n, F H i = a i) ∧
        ∀ b, ∃ H : Set ℕ, (∀ k, Meets H (Q k)) ∧ InitialSegment v (setReal H) ∧ b < F H n)
    (w₀ w₁ : List Bool) :
    ∃ (v₀ v₁ : List Bool) (j n₀ n₁ : ℕ) (a : ℕ → ℕ),
      w₀ <+: v₀ ∧ w₁ <+: v₁ ∧
      (bif j.bodd then n₁ else n₀) ≤ a j ∧
      (∀ H₀ H₁ : Set ℕ, (∀ k, Meets H₀ (Q k)) → (∀ k, Meets H₁ (Q k)) →
        InitialSegment v₀ (setReal H₀) → InitialSegment v₁ (setReal H₁) →
        ∀ i ≤ j, alternatingClock (F H₀) (F H₁) i = a i) ∧
      (∀ b, ∃ H : Set ℕ, (∀ k, Meets H (Q k)) ∧ InitialSegment v₀ (setReal H) ∧ b < F H n₀) ∧
      (∀ b, ∃ H : Set ℕ, (∀ k, Meets H (Q k)) ∧ InitialSegment v₁ (setReal H) ∧ b < F H n₁) := by
  obtain ⟨n₀,v₀,a₀,hw₀,hfix₀,hlarge₀⟩ := hgrowth w₀
  obtain ⟨n₁,v₁,a₁,hw₁,hfix₁,hlarge₁⟩ := hgrowth w₁
  obtain ⟨H₀,hv₀,hH₀⟩ := exists_generic_extending v₀ Q hd ho
  obtain ⟨H₁,hv₁,hH₁⟩ := exists_generic_extending v₁ Q hd ho
  obtain ⟨j,hbound,_,hagree⟩ := exists_alternatingClock_boundary (F H₀) (F H₁) n₀ n₁
    (habove H₀ hH₀) (habove H₁ hH₁)
  refine ⟨v₀,v₁,j,n₀,n₁,alternatingClock (F H₀) (F H₁),hw₀,hw₁,hbound,?_,hlarge₀,hlarge₁⟩
  intro K₀ K₁ hK₀ hK₁ hvK₀ hvK₁
  exact hagree (F K₀) (F K₁)
    (fun i hi => (hfix₀ K₀ hK₀ hvK₀ i hi).trans (hfix₀ H₀ hH₀ hv₀ i hi).symm)
    (fun i hi => (hfix₁ K₁ hK₁ hvK₁ i hi).trans (hfix₁ H₁ hH₁ hv₁ i hi).symm)

/-- Decide a finite table on an actual generic extension of the given word. -/
theorem exists_clock_table_extension
    (Q : ℕ → Set (List Bool)) (hd : ∀ n, Dense (Q n)) (ho : ∀ n, Open (Q n))
    (F : Set ℕ → ℕ → ℕ)
    (hc : ∀ H, (∀ k, Meets H (Q k)) → ∀ N, ∃ m, ∀ K,
      (∀ k, Meets K (Q k)) → InitialSegment (realPrefix (setReal H) m) (setReal K) →
      ∀ i < N, F H i = F K i)
    (w : List Bool) (N : ℕ) :
    ∃ (H : Set ℕ) (v : List Bool), (∀ k, Meets H (Q k)) ∧
      InitialSegment v (setReal H) ∧ w <+: v ∧
      ∀ K, (∀ k, Meets K (Q k)) → InitialSegment v (setReal K) →
        ∀ i < N, F K i = F H i := by
  obtain ⟨H,hw,hH⟩ := exists_generic_extending w Q hd ho
  obtain ⟨m,hm⟩ := hc H hH N
  let v := realPrefix (setReal H) (max w.length m)
  refine ⟨H,v,hH,realPrefix_initialSegment _ _,hw.prefix_realPrefix (Nat.le_max_left _ _),?_⟩
  intro K hK hv i hi
  exact (hm K hK (hv.of_prefix
    ((realPrefix_initialSegment (setReal H) m).prefix_realPrefix
      (by simp only [realPrefix_length]; exact Nat.le_max_right _ _))) i hi).symm

/-- Every rectangle has an actual starting state for tail steering. The initial
output prefix is allowed to depend on the rectangle, as required by density. -/
theorem exists_clock_tail_initial
    (Q : ℕ → Set (List Bool)) (hd : ∀ n, Dense (Q n)) (ho : ∀ n, Open (Q n))
    (F : Set ℕ → ℕ → ℕ)
    (hs : ∀ H, (∀ k, Meets H (Q k)) → StrictMono (F H))
    (habove : ∀ H, (∀ k, Meets H (Q k)) → ∀ n, n < F H n)
    (hc : ∀ H, (∀ k, Meets H (Q k)) → ∀ N, ∃ m, ∀ K,
      (∀ k, Meets K (Q k)) → InitialSegment (realPrefix (setReal H) m) (setReal K) →
      ∀ i < N, F H i = F K i)
    (hg : ClockGrowth Q F) (w : Fin 4 → List Bool) :
    ∃ (v : Fin 4 → List Bool) (j m : ℕ) (u : List Bool),
      (∀ i, w i <+: v i) ∧ ClockTailInvariant Q F j m u v := by
  classical
  have hg' : ∀ w : List Bool,
      ∃ (n : ℕ) (v : List Bool) (a : ℕ → ℕ), w <+: v ∧
        (∀ H : Set ℕ, (∀ k, Meets H (Q k)) → InitialSegment v (setReal H) →
          ∀ i < n, F H i = a i) ∧
        ∀ b, ∃ H : Set ℕ, (∀ k, Meets H (Q k)) ∧ InitialSegment v (setReal H) ∧ b < F H n := by
    intro t
    obtain ⟨n,v,a,ht,hfix,hu⟩ := hg t
    refine ⟨n,v,a,ht,fun H hH hv i hi => hfix i hi H ⟨hH,hv⟩,?_⟩
    intro b
    obtain ⟨H,hH,hb⟩ := hu b
    exact ⟨H,hH.1,hH.2,hb⟩
  obtain ⟨v₀,v₁,j,n₀,n₁,a,hw₀,hw₁,hbound,ha,hu₀,hu₁⟩ :=
    exists_clock_boundary_cylinders Q hd ho F habove hg' (w 0) (w 1)
  obtain ⟨H₀,hv₀,hH₀⟩ := exists_generic_extending v₀ Q hd ho
  obtain ⟨H₁,hv₁,hH₁⟩ := exists_generic_extending v₁ Q hd ho
  obtain ⟨H₂,v₂,hH₂,hv₂,hw₂,hfix₂⟩ := exists_clock_table_extension Q hd ho F hc (w 2) (a j+1)
  obtain ⟨H₃,v₃,hH₃,hv₃,hw₃,hfix₃⟩ := exists_clock_table_extension Q hd ho F hc (w 3) (a j+1)
  obtain ⟨n₂,s₂,b₂,hvs₂,_,hus₂⟩ := hg v₂
  obtain ⟨n₃,s₃,b₃,hvs₃,_,hus₃⟩ := hg v₃
  let v : Fin 4 → List Bool := ![v₀,v₁,s₂,s₃]
  let A := clockReal (F H₀) (F H₁) (F H₂) (F H₃)
  let u := realPrefix (setReal A) (j+1)
  have hfix := ha H₀ H₁ hH₀ hH₁ hv₀ hv₁
  have hsmall (i : ℕ) (hi : i ≤ j) : a i < a j+1 := by
    rw [← hfix i hi,← hfix j le_rfl]
    exact Nat.lt_succ_of_le ((strictMono_alternatingClock (habove H₀ hH₀)
      (habove H₁ hH₁)).monotone hi)
  have hu₀' : ClockUnbounded Q F v₀ n₀ := by
    intro b
    obtain ⟨H,hH,hv,hb⟩ := hu₀ b
    exact ⟨H,⟨hH,hv⟩,hb⟩
  have hu₁' : ClockUnbounded Q F v₁ n₁ := by
    intro b
    obtain ⟨H,hH,hv,hb⟩ := hu₁ b
    exact ⟨H,⟨hH,hv⟩,hb⟩
  refine ⟨v,j,a j,u,?_,?_,?_,?_,?_⟩
  · intro i
    fin_cases i
    · exact hw₀
    · exact hw₁
    · exact hw₂.trans hvs₂
    · exact hw₃.trans hvs₃
  · simp [u]
  · intro H hH
    have h0 : ClockCylinder Q v₀ (H 0) := hH 0
    have h1 : ClockCylinder Q v₁ (H 1) := hH 1
    have h2 : ClockCylinder Q s₂ (H 2) := hH 2
    have h3 : ClockCylinder Q s₃ (H 3) := hH 3
    have he := ha (H 0) (H 1) h0.1 h1.1 h0.2 h1.2
    refine ⟨he j le_rfl,?_⟩
    intro i hi
    have hij : i ≤ j := by
      have hi' : i < j+1 := by simpa only [u,realPrefix_length] using hi
      omega
    have he₂ := hfix₂ (H 2) h2.1 (h2.2.of_prefix hvs₂) (a i) (hsmall i hij)
    have he₃ := hfix₃ (H 3) h3.1 (h3.2.of_prefix hvs₃) (a i) (hsmall i hij)
    simp only [u,realPrefix,List.getElem_ofFn,A,setReal,clockReal,Set.mem_ofPred_eq,
      he i hij,hfix i hij,he₂,he₃]
  · cases hj : j.bodd
    · have hb : n₀ ≤ a j := by simpa [hj] using hbound
      simpa [v,activeClockIndex,hj] using hu₀'.of_le hs hb
    · have hb : n₁ ≤ a j := by simpa [hj] using hbound
      simpa [v,activeClockIndex,hj] using hu₁'.of_le hs hb
  · cases hj : j.bodd
    · exact ⟨n₁,n₂,n₃,by simpa [v,inactiveClockIndex,hj] using hu₁',hus₂,hus₃⟩
    · exact ⟨n₀,n₂,n₃,by simpa [v,inactiveClockIndex,hj] using hu₀',hus₂,hus₃⟩

end TuringJump.Coding
