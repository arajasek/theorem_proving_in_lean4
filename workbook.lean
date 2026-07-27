section props

variable (p q r : Prop)

-- commutativity of ∧ and ∨
example : p ∧ q ↔ q ∧ p := Iff.intro (fun h: p ∧ q => And.intro h.right h.left) (fun h: q ∧ p => And.intro h.right h.left)
example : p ∨ q ↔ q ∨ p := ⟨fun h => Or.elim h (fun hp => Or.intro_right q hp) (fun hq => Or.intro_left p hq), fun h => Or.elim h (fun hq => Or.intro_right p hq) (fun hp => Or.intro_left q hp)⟩ 

-- associativity of ∧ and ∨
example : (p ∧ q) ∧ r ↔ p ∧ (q ∧ r) := ⟨fun h => ⟨h.left.left, ⟨h.left.right, h.right⟩  ⟩, fun h => ⟨⟨h.left, h.right.left⟩, h.right.right⟩⟩ 
example : (p ∨ q) ∨ r ↔ p ∨ (q ∨ r) := Iff.intro (fun h => Or.elim h (fun hpq => Or.elim hpq (fun hp => Or.intro_left (q ∨ r) hp) (fun hq => Or.intro_right p (Or.intro_left r hq))) (fun hr => Or.intro_right p (Or.intro_right q hr))) 
  (fun hpqr => Or.elim hpqr (fun hp => Or.intro_left r (Or.intro_left q hp)) (fun hqr => Or.elim hqr (fun hq => Or.intro_left r (Or.intro_right p hq)) (fun hr => Or.intro_right (p ∨ q) hr)))

-- distributivity
example : p ∧ (q ∨ r) ↔ (p ∧ q) ∨ (p ∧ r) := sorry
example : p ∨ (q ∧ r) ↔ (p ∨ q) ∧ (p ∨ r) := sorry

-- other properties
example : (p → (q → r)) ↔ (p ∧ q → r) := sorry
example : ((p ∨ q) → r) ↔ (p → r) ∧ (q → r) := sorry
example : ¬(p ∨ q) ↔ ¬p ∧ ¬q := sorry
example : ¬p ∨ ¬q → ¬(p ∧ q) := sorry
example : ¬(p ∧ ¬p) := sorry
example : p ∧ ¬q → ¬(p → q) := sorry
example : ¬p → (p → q) := sorry
example : (¬p ∨ q) → (p → q) := sorry
example : p ∨ False ↔ p := sorry
example : p ∧ False ↔ False := sorry
example : (p → q) → (¬q → ¬p) := sorry

end props

section PropClassical

open Classical

variable (p q r : Prop)

example : (p → q ∨ r) → ((p → q) ∨ (p → r)) := fun hpqr => byCases 
  (fun hp: p => Or.elim (hpqr hp) (fun hq: q => Or.intro_left (p -> r) (fun hp': p => hq)) (fun hr: r => Or.intro_right (p -> q) (fun hp': p => hr))) 
  (fun hnp: ¬p => Or.intro_left (p -> r) (fun hp: p => False.elim (hnp hp)))

example : ¬(p ∧ q) → ¬p ∨ ¬q := fun hnpaq => byCases 
  (fun hp: p => byCases
    (fun hq: q => False.elim (hnpaq (And.intro hp hq)))
    (fun hnq: ¬q => Or.intro_right (p -> False) hnq))
  (fun hnp: ¬ p => Or.intro_left (q -> False) hnp)

example : ¬(p → q) → p ∧ ¬q := fun hnpq => byCases 
  (fun hp: p => byCases
    (fun hq: q => False.elim (hnpq (fun _ => hq)))
    (fun hnq: ¬q => And.intro hp hnq))
  (fun hnp : ¬p => False.elim (hnpq (fun h1 : p => False.elim (hnp h1))))
    
example : p ∨ ¬p := em p
example : (((p → q) → p) → p) := byCases 
  (fun hp: p => fun _ => hp)
  (fun hnp: ¬p => fun h => h fun hp => False.elim (hnp hp))

end PropClassical
