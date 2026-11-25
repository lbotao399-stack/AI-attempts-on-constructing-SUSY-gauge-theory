namespace ReplacementControl
axiom originalInput (n : Nat) : 0 ≤ n
theorem originalFirst (n : Nat) : 0 ≤ n := originalInput n
theorem originalSecond (n : Nat) : 0 ≤ n + 1 := originalFirst (n+1)
theorem first (n : Nat) : 0 ≤ n := Nat.zero_le n
theorem second (n : Nat) : 0 ≤ n + 1 := originalFirst (n+1)
theorem wrong : True := True.intro
end ReplacementControl
