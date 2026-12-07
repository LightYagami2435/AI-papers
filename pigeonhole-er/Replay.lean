import ChainSinz.Tovey.Codec

open ChainSinz
private def parseLine (line : String) := (line.trimAscii.toString.splitOn " ").filter (· != "")
private def parse (src : String) : Except String (Nat × Certificate) := do
  let lines := src.trimAscii.toString.splitOn "\n"
  let header :: data := lines | throw "missing header"
  let [ns,es,rs] := parseLine header | throw "expected holes, gates, resolutions"
  let some n := ns.toNat? | throw "invalid hole count"
  let some e := es.toNat? | throw "invalid gate count"
  let some r := rs.toNat? | throw "invalid resolution count"
  if n == 0 || data.length != e+r then throw "invalid size or line count"
  let gates ← (data.take e).mapM fun line => do
    let [a,b] := parseLine line | throw "invalid gate"
    let some x := a.toInt? | throw "invalid operand"
    let some y := b.toInt? | throw "invalid operand"
    pure (x,y)
  let steps ← (data.drop e).mapM fun line => do
    let [a,b,p] := parseLine line | throw "invalid step"
    let some i := a.toNat? | throw "invalid first parent"
    let some j := b.toNat? | throw "invalid second parent"
    let some z := p.toInt? | throw "invalid pivot"
    pure (i,j,z)
  return (n,⟨gates.toArray, steps⟩)

def main (args : List String) : IO UInt32 := do
  let some (grouped,path) := (match args with
    | [path] => some (false,path)
    | ["--tovey",path] => some (true,path)
    | _ => none) | IO.eprintln "usage: replay [--tovey] certificate.txt"; return 2
  match parse (← IO.FS.readFile path) with
  | .error msg => IO.eprintln msg; return 2
  | .ok (n,c) =>
    if (if grouped then Tovey.check n c else c.check n) then
      let count := if grouped then (Tovey.inputs n).length else (inputs n).length
      IO.println s!"accepted n={n} inputs={count} gates={c.gates.size} resolutions={c.steps.length}"
      return 0
    else IO.eprintln "rejected"; return 1
