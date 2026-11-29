theorem congrFunctionUniverse (a b c d : Bool) (h1 : a = b) (h2 : c = d) :
    Bool.and a c = Bool.and b d := by
  exact congr (congrArg Bool.and h1) h2
