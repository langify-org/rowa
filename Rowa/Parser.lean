import Rowa.Syntax

namespace Rowa

inductive TokKind where
  | lowerIdent (s : String)
  | upperIdent (s : String)
  | intLit     (n : Int)
  | strLit     (s : String)
  -- Keywords
  | kwPub | kwFn | kwLet | kwIf | kwElse | kwMatch
  | kwEffect | kwExtern | kwImport | kwEnum | kwHandle | kwWith | kwResume | kwType
  | kwTrue | kwFalse
  -- Multi-char symbols
  | plusPlus | eqEq | bangEq | le | ge | shl | shrU | andAnd | orOr
  | thinArrow | fatArrow | dotDotDot
  -- Single-char symbols
  | plus | minus | star | slash | percent
  | amp | pipe | caret
  | lt | gt | eq | bang | colon | comma | semi | dot
  | lParen | rParen | lBrace | rBrace | lBracket | rBracket
  | eof
  deriving Repr, BEq, Inhabited

structure Token where
  kind : TokKind
  line : Nat
  col  : Nat
  deriving Repr, BEq, Inhabited

private def isIdentStart (c : Char) : Bool :=
  c.isAlpha || c == '_'

private def isIdentCont (c : Char) : Bool :=
  c.isAlphanum || c == '_'

private def classifyIdent (s : String) : TokKind :=
  match s with
  | "pub"    => .kwPub
  | "fn"     => .kwFn
  | "let"    => .kwLet
  | "if"     => .kwIf
  | "else"   => .kwElse
  | "match"  => .kwMatch
  | "effect" => .kwEffect
  | "extern" => .kwExtern
  | "import" => .kwImport
  | "enum"   => .kwEnum
  | "handle" => .kwHandle
  | "with"   => .kwWith
  | "resume" => .kwResume
  | "type"   => .kwType
  | "true"   => .kwTrue
  | "false"  => .kwFalse
  | _ =>
    match s.toList with
    | c :: _ => if c.isUpper then .upperIdent s else .lowerIdent s
    | []     => .lowerIdent s

/-- Tokenize source code into an array of positioned tokens. -/
partial def tokenize (src : String) : Except String (Array Token) := do
  let chars := src.toList.toArray
  let n := chars.size
  let rec loop (i : Nat) (line col : Nat) (acc : Array Token) : Except String (Array Token) := do
    if i >= n then
      return acc.push { kind := .eof, line, col }
    else
      let c := chars[i]!
      if c == '\n' then
        loop (i + 1) (line + 1) 1 acc
      else if c == ' ' || c == '\t' || c == '\r' then
        loop (i + 1) line (col + 1) acc
      else if c == '/' && i + 1 < n && chars[i + 1]! == '/' then
        let rec skipLine (j : Nat) (cCol : Nat) : Nat × Nat :=
          if j >= n || chars[j]! == '\n' then (j, cCol)
          else skipLine (j + 1) (cCol + 1)
        let (j, cCol) := skipLine (i + 2) (col + 2)
        loop j line cCol acc
      else if c == '/' && i + 1 < n && chars[i + 1]! == '*' then
        let rec skipBlock (j : Nat) (ln cl : Nat) : Except String (Nat × Nat × Nat) :=
          if j + 1 >= n then
            throw s!"{line}:{col}: unterminated block comment"
          else if chars[j]! == '*' && chars[j + 1]! == '/' then
            pure (j + 2, ln, cl + 2)
          else if chars[j]! == '\n' then
            skipBlock (j + 1) (ln + 1) 1
          else
            skipBlock (j + 1) ln (cl + 1)
        let (j, ln, cl) ← skipBlock (i + 2) line (col + 2)
        loop j ln cl acc
      else if c == '"' then
        let rec readStr (j : Nat) (ln cl : Nat) (buf : List Char) : Except String (String × Nat × Nat × Nat) :=
          if j >= n then
            throw s!"{line}:{col}: unterminated string literal"
          else
            let ch := chars[j]!
            if ch == '"' then
              pure (String.ofList buf.reverse, j + 1, ln, cl + 1)
            else if ch == '\\' then
              if j + 1 >= n then
                throw s!"{ln}:{cl}: unfinished escape sequence in string"
              else
                let esc := match chars[j + 1]! with
                  | 'n'  => '\n'
                  | 't'  => '\t'
                  | 'r'  => '\r'
                  | '"'  => '"'
                  | '\\' => '\\'
                  | other => other
                readStr (j + 2) ln (cl + 2) (esc :: buf)
            else if ch == '\n' then
              readStr (j + 1) (ln + 1) 1 (ch :: buf)
            else
              readStr (j + 1) ln (cl + 1) (ch :: buf)
        let (s, j, ln, cl) ← readStr (i + 1) line (col + 1) []
        loop j ln cl (acc.push { kind := .strLit s, line, col })
      else if c.isDigit then
        let rec readDigits (j : Nat) (buf : List Char) : Nat × List Char :=
          if j < n && chars[j]!.isDigit then
            readDigits (j + 1) (chars[j]! :: buf)
          else
            (j, buf)
        let (j, revDigits) := readDigits i []
        let numStr := String.ofList revDigits.reverse
        match numStr.toInt? with
        | some v => loop j line (col + (j - i)) (acc.push { kind := .intLit v, line, col })
        | none   => throw s!"{line}:{col}: invalid integer literal '{numStr}'"
      else if isIdentStart c then
        let rec readId (j : Nat) (buf : List Char) : Nat × List Char :=
          if j < n && isIdentCont chars[j]! then
            readId (j + 1) (chars[j]! :: buf)
          else
            (j, buf)
        let (j, revId) := readId i []
        let idStr := String.ofList revId.reverse
        loop j line (col + (j - i)) (acc.push { kind := classifyIdent idStr, line, col })
      else if c == '.' && i + 2 < n && chars[i + 1]! == '.' && chars[i + 2]! == '.' then
        loop (i + 3) line (col + 3) (acc.push { kind := .dotDotDot, line, col })
      else
        let twoChar? : Option TokKind :=
          if i + 1 < n then
            match c, chars[i + 1]! with
            | '+', '+' => some .plusPlus
            | '=', '=' => some .eqEq
            | '!', '=' => some .bangEq
            | '<', '=' => some .le
            | '>', '=' => some .ge
            | '<', '<' => some .shl
            | '>', '>' => some .shrU
            | '&', '&' => some .andAnd
            | '|', '|' => some .orOr
            | '-', '>' => some .thinArrow
            | '=', '>' => some .fatArrow
            | _, _     => none
          else none
        match twoChar? with
        | some k => loop (i + 2) line (col + 2) (acc.push { kind := k, line, col })
        | none =>
          let oneChar? : Option TokKind :=
            match c with
            | '+' => some .plus
            | '-' => some .minus
            | '*' => some .star
            | '/' => some .slash
            | '%' => some .percent
            | '&' => some .amp
            | '|' => some .pipe
            | '^' => some .caret
            | '<' => some .lt
            | '>' => some .gt
            | '=' => some .eq
            | '!' => some .bang
            | ':' => some .colon
            | ',' => some .comma
            | ';' => some .semi
            | '.' => some .dot
            | '(' => some .lParen
            | ')' => some .rParen
            | '{' => some .lBrace
            | '}' => some .rBrace
            | '[' => some .lBracket
            | ']' => some .rBracket
            | _   => none
          match oneChar? with
          | some k => loop (i + 1) line (col + 1) (acc.push { kind := k, line, col })
          | none   => throw s!"{line}:{col}: unexpected character '{c}'"
  loop 0 1 1 #[]

/-! ## Recursive-descent parser -/

structure PState where
  toks : Array Token
  pos  : Nat := 0

abbrev ParserM (α : Type) := StateT PState (Except String) α

private def peek (offset : Nat := 0) : ParserM Token := do
  let st ← get
  let idx := st.pos + offset
  if idx < st.toks.size then
    return st.toks[idx]!
  else
    return st.toks.back? |>.getD { kind := .eof, line := 1, col := 1 }

private def prevLine : ParserM Nat := do
  let st ← get
  if st.pos > 0 && st.pos - 1 < st.toks.size then
    return st.toks[st.pos - 1]!.line
  else
    return 0

private def bump : ParserM Token := do
  let tok ← peek 0
  modify fun st => { st with pos := st.pos + 1 }
  return tok

private def failAt {α : Type} (tok : Token) (msg : String) : ParserM α :=
  throw s!"{tok.line}:{tok.col}: {msg} (got {repr tok.kind})"

private def expect (k : TokKind) (desc : String) : ParserM Token := do
  let tok ← peek 0
  if tok.kind == k then
    bump
  else
    failAt tok s!"expected {desc}"

private def eat (k : TokKind) : ParserM Bool := do
  let tok ← peek 0
  if tok.kind == k then
    let _ ← bump
    return true
  else
    return false

private def expectLowerIdent (desc : String := "identifier") : ParserM String := do
  let tok ← peek 0
  match tok.kind with
  | .lowerIdent s => let _ ← bump; return s
  | _             => failAt tok s!"expected {desc}"

private def expectUpperIdent (desc : String := "UpperCase identifier") : ParserM String := do
  let tok ← peek 0
  match tok.kind with
  | .upperIdent s => let _ ← bump; return s
  | _             => failAt tok s!"expected {desc}"

private def expectTypeGt : ParserM Unit := do
  let tok ← peek 0
  match tok.kind with
  | .gt =>
    let _ ← bump
  | .shrU =>
    modify fun st =>
      let updated := { tok with kind := .gt, col := tok.col + 1 }
      { st with toks := st.toks.set! st.pos updated }
  | _ =>
    failAt tok "expected '>' after type arguments"

/-! ### Type Annotations -/

mutual
partial def parseTyExpr : ParserM TyExpr := do
  let lhs ← parseTyAtom
  if ← eat .thinArrow then
    let ret ← parseTyExpr
    let eff ← parseOptEffRow
    return .arrow [lhs] ret eff
  else
    return lhs

partial def parseOptEffRow : ParserM (Option (List String × Option String)) := do
  if ← eat .slash then
    let _ ← expect .lBrace "'{' for effect row"
    if ← eat .rBrace then
      return some ([], none)
    let mut effs : List String := []
    let mut rest : Option String := none
    let firstTok ← peek 0
    match firstTok.kind with
    | .lowerIdent rv =>
      let _ ← bump
      rest := some rv
    | _ =>
      let e0 ← expectUpperIdent "effect name"
      effs := [e0]
      while ← eat .comma do
        let e ← expectUpperIdent "effect name"
        effs := effs ++ [e]
      if ← eat .pipe then
        let rv ← expectLowerIdent "effect row variable"
        rest := some rv
    let _ ← expect .rBrace "'}'"
    return some (effs, rest)
  else
    return none

partial def parseTyAtom : ParserM TyExpr := do
  let tok ← peek 0
  match tok.kind with
  | .upperIdent s =>
    let _ ← bump
    if ← eat .lt then
      let mut args := [← parseTyExpr]
      while ← eat .comma do
        args := args ++ [← parseTyExpr]
      let _ ← expectTypeGt
      return .app s args
    else
      return .con s
  | .lowerIdent s =>
    let _ ← bump
    return .var s
  | .lParen =>
    let _ ← bump
    if ← eat .rParen then
      if ← eat .thinArrow then
        let ret ← parseTyExpr
        let eff ← parseOptEffRow
        return .arrow [] ret eff
      else
        return .con "Unit"
    let first ← parseTyExpr
    if ← eat .comma then
      let mut params := [first]
      params := params ++ [← parseTyExpr]
      while ← eat .comma do
        params := params ++ [← parseTyExpr]
      let _ ← expect .rParen "')'"
      let _ ← expect .thinArrow "'->'"
      let ret ← parseTyExpr
      let eff ← parseOptEffRow
      return .arrow params ret eff
    else
      let _ ← expect .rParen "')'"
      if ← eat .thinArrow then
        let ret ← parseTyExpr
        let eff ← parseOptEffRow
        return .arrow [first] ret eff
      else
        return first
  | .lBrace =>
    let _ ← bump
    let mut fields : List (String × TyExpr) := []
    let mut rest : Option String := none
    if !(← eat .rBrace) then
      let l0 ← expectLowerIdent "field name"
      let _ ← expect .colon "':'"
      let t0 ← parseTyExpr
      fields := [(l0, t0)]
      while ← eat .comma do
        if (← peek 0).kind == .rBrace then break
        let l ← expectLowerIdent "field name"
        let _ ← expect .colon "':'"
        let t ← parseTyExpr
        fields := fields ++ [(l, t)]
      if ← eat .pipe then
        rest := some (← expectLowerIdent "row variable")
      let _ ← expect .rBrace "'}'"
    return .record fields rest
  | .lBracket =>
    let _ ← bump
    let mut cases : List (String × Option TyExpr) := []
    let mut rest : Option String := none
    if !(← eat .rBracket) then
      let parseCase : ParserM (String × Option TyExpr) := do
        let tag ← expectUpperIdent "variant tag"
        if ← eat .lParen then
          let payload ← parseTyExpr
          let _ ← expect .rParen "')'"
          return (tag, some payload)
        else
          return (tag, none)
      let c0 ← parseCase
      cases := [c0]
      while ← eat .pipe do
        let nextTok ← peek 0
        match nextTok.kind with
        | .lowerIdent rv =>
          let _ ← bump
          rest := some rv
          break
        | _ =>
          let c ← parseCase
          cases := cases ++ [c]
      let _ ← expect .rBracket "']'"
    return .variant cases rest
  | _ => failAt tok "expected type expression"
end

/-! ### Expressions -/

private def binOpInfo (k : TokKind) : Option (Nat × BinOp) :=
  match k with
  | .orOr     => some (1, .or)
  | .andAnd   => some (2, .and)
  | .pipe     => some (3, .bitOr)
  | .caret    => some (4, .bitXor)
  | .amp      => some (5, .bitAnd)
  | .eqEq     => some (6, .eq)
  | .bangEq   => some (6, .neq)
  | .lt       => some (7, .lt)
  | .le       => some (7, .le)
  | .gt       => some (7, .gt)
  | .ge       => some (7, .ge)
  | .shl      => some (8, .shl)
  | .shrU     => some (8, .shrU)
  | .plus     => some (9, .add)
  | .minus    => some (9, .sub)
  | .plusPlus => some (9, .strConcat)
  | .star     => some (10, .mul)
  | .slash    => some (10, .div)
  | .percent  => some (10, .mod)
  | _         => none

mutual
partial def parseExpr (minPrec : Nat := 1) : ParserM Expr := do
  let mut lhs ← parseUnary
  while true do
    let tok ← peek 0
    let pLine ← prevLine
    if tok.kind == .minus && tok.line > pLine then
      break
    match binOpInfo tok.kind with
    | some (prec, op) =>
      if prec < minPrec then
        break
      let _ ← bump
      let rhs ← parseExpr (prec + 1)
      lhs := .binOp op lhs rhs
    | none => break
  return lhs

partial def parseUnary : ParserM Expr := do
  let tok ← peek 0
  match tok.kind with
  | .minus =>
    let _ ← bump
    let e ← parseUnary
    return .unaryNeg e
  | .bang =>
    let _ ← bump
    let e ← parseUnary
    return .unaryNot e
  | _ => parsePostfix

partial def parsePostfix : ParserM Expr := do
  let mut e ← parseAtom
  while true do
    let tok ← peek 0
    let pLine ← prevLine
    match tok.kind with
    | .dot =>
      let _ ← bump
      let lbl ← expectLowerIdent "field name"
      e := .field e lbl
    | .lParen =>
      if tok.line > pLine then
        break
      let args ← parseArgList
      e := .app e args
    | .lBracket =>
      if tok.line > pLine then
        break
      let _ ← bump
      let idx ← parseExpr
      let _ ← expect .rBracket "']' after array index"
      e := .arrIndex e idx
    | _ => break
  return e

partial def parseArgList : ParserM (List Expr) := do
  let _ ← expect .lParen "'('"
  if ← eat .rParen then
    return []
  let mut args := [← parseExpr]
  while ← eat .comma do
    if (← peek 0).kind == .rParen then break
    args := args ++ [← parseExpr]
  let _ ← expect .rParen "')'"
  return args

partial def parseAtom : ParserM Expr := do
  let tok ← peek 0
  match tok.kind with
  | .intLit n => let _ ← bump; return .litInt n
  | .strLit s => let _ ← bump; return .litStr s
  | .kwTrue   => let _ ← bump; return .litBool true
  | .kwFalse  => let _ ← bump; return .litBool false
  | .kwResume =>
    let _ ← bump
    let _ ← expect .lParen "'(' after resume"
    if ← eat .rParen then
      return .resume .litUnit
    let arg ← parseExpr
    let _ ← expect .rParen "')'"
    return .resume arg
  | .kwIf     => parseIf
  | .kwMatch  => parseMatch
  | .kwHandle => parseHandle
  | .kwFn     => parseLambda
  | .lowerIdent s =>
    let _ ← bump
    return .var s
  | .upperIdent s =>
    let _ ← bump
    if ← eat .dot then
      let nextTok ← peek 0
      match nextTok.kind with
      | .lowerIdent opName =>
        let _ ← bump
        let args ← parseArgList
        return .perform s opName args
      | .upperIdent ctorName =>
        let ctorTok ← bump
        if (← peek 0).kind == .lParen && (← peek 0).line == ctorTok.line then
          let args ← parseArgList
          return .ctor (some s) ctorName args
        else
          return .ctor (some s) ctorName []
      | _ => failAt nextTok "expected effect operation or enum constructor after '.'"
    else if (← peek 0).kind == .lParen && (← peek 0).line == tok.line then
      let args ← parseArgList
      return .ctor none s args
    else
      return .ctor none s []
  | .lParen =>
    let _ ← bump
    if ← eat .rParen then
      return .litUnit
    let inner ← parseExpr
    let _ ← expect .rParen "')'"
    return inner
  | .lBracket =>
    let _ ← bump
    if ← eat .rBracket then
      return .arrLit []
    let mut elems := [← parseExpr]
    while ← eat .comma do
      if (← peek 0).kind == .rBracket then break
      elems := elems ++ [← parseExpr]
    let _ ← expect .rBracket "']' after array literal"
    return .arrLit elems
  | .lBrace =>
    let t1 ← peek 1
    let t2 ← peek 2
    if t1.kind == .rBrace then
      let _ ← bump
      let _ ← bump
      return .recLit []
    else if t1.kind == .dotDotDot then
      parseRecordUpdate
    else
      match t1.kind, t2.kind with
      | .lowerIdent _, .colon => parseRecordLit
      | _, _                  => parseBlock
  | _ => failAt tok "expected expression"

partial def parseRecordLit : ParserM Expr := do
  let _ ← expect .lBrace "'{'"
  let mut fields : List (String × Expr) := []
  if !(← eat .rBrace) then
    let l0 ← expectLowerIdent "field name"
    let _ ← expect .colon "':'"
    let e0 ← parseExpr
    fields := [(l0, e0)]
    while ← eat .comma do
      if (← peek 0).kind == .rBrace then break
      let l ← expectLowerIdent "field name"
      let _ ← expect .colon "':'"
      let e ← parseExpr
      fields := fields ++ [(l, e)]
    let _ ← expect .rBrace "'}'"
  return .recLit fields

partial def parseRecordUpdate : ParserM Expr := do
  let _ ← expect .lBrace "'{'"
  let _ ← expect .dotDotDot "'...'"
  let base ← parseExpr
  let _ ← expect .comma "','"
  let mut fields : List (String × Expr) := []
  let l0 ← expectLowerIdent "field name"
  let _ ← expect .colon "':'"
  let e0 ← parseExpr
  fields := [(l0, e0)]
  while ← eat .comma do
    if (← peek 0).kind == .rBrace then break
    let l ← expectLowerIdent "field name"
    let _ ← expect .colon "':'"
    let e ← parseExpr
    fields := fields ++ [(l, e)]
  let _ ← expect .rBrace "'}'"
  return .recUpdate base fields

partial def parseBlock : ParserM Expr := do
  let _ ← expect .lBrace "'{'"
  if ← eat .rBrace then
    return .litUnit
  let res ← parseBlockItems
  let _ ← expect .rBrace "'}'"
  return res

partial def parseBlockItems : ParserM Expr := do
  if ← eat .kwLet then
    let name ← expectLowerIdent "variable name"
    if ← eat .colon then
      let _ ← parseTyExpr
    let _ ← expect .eq "'='"
    let val ← parseExpr
    let _ ← eat .semi
    if (← peek 0).kind == .rBrace then
      return .letIn name val .litUnit
    else
      let rest ← parseBlockItems
      return .letIn name val rest
  else
    let e ← parseExpr
    let _ ← eat .semi
    if (← peek 0).kind == .rBrace then
      return e
    else
      let rest ← parseBlockItems
      return .letIn "_seq" e rest

partial def parseIf : ParserM Expr := do
  let _ ← expect .kwIf "'if'"
  let cond ← parseExpr
  let thenBr ← parseBlock
  if ← eat .kwElse then
    if (← peek 0).kind == .kwIf then
      let elseBr ← parseIf
      return .ifThenElse cond thenBr elseBr
    else
      let elseBr ← parseBlock
      return .ifThenElse cond thenBr elseBr
  else
    return .ifThenElse cond thenBr .litUnit

partial def parseLambda : ParserM Expr := do
  let _ ← expect .kwFn "'fn'"
  let _ ← expect .lParen "'('"
  let mut params : List String := []
  if !(← eat .rParen) then
    let p0 ← expectLowerIdent "parameter name"
    if ← eat .colon then
      let _ ← parseTyExpr
    params := [p0]
    while ← eat .comma do
      if (← peek 0).kind == .rParen then break
      let p ← expectLowerIdent "parameter name"
      if ← eat .colon then
        let _ ← parseTyExpr
      params := params ++ [p]
    let _ ← expect .rParen "')'"
  if ← eat .fatArrow then
    let body ← parseExpr
    return .lam params body
  else
    let body ← parseBlock
    return .lam params body

partial def parseMatch : ParserM Expr := do
  let _ ← expect .kwMatch "'match'"
  let scr ← parseExpr
  let _ ← expect .lBrace "'{'"
  let mut arms : List (Pattern × Expr) := []
  while (← peek 0).kind != .rBrace && (← peek 0).kind != .eof do
    let pat ← parsePattern
    let _ ← expect .fatArrow "'=>'"
    let armBody ← parseExpr
    let _ ← eat .comma
    let _ ← eat .semi
    arms := arms ++ [(pat, armBody)]
  let _ ← expect .rBrace "'}'"
  return .matchExpr scr arms

partial def parsePattern : ParserM Pattern := do
  let tok ← peek 0
  match tok.kind with
  | .upperIdent s =>
    let _ ← bump
    let (enumOpt, ctorName) ← if ← eat .dot then
      let c ← expectUpperIdent "enum constructor name"
      pure (some s, c)
    else
      pure (none, s)
    if ← eat .lParen then
      let mut binds : List (Option String) := []
      if !(← eat .rParen) then
        let v0 ← expectLowerIdent "pattern variable"
        binds := [if v0 == "_" then none else some v0]
        while ← eat .comma do
          if (← peek 0).kind == .rParen then break
          let v ← expectLowerIdent "pattern variable"
          binds := binds ++ [if v == "_" then none else some v]
        let _ ← expect .rParen "')'"
      return .ctor enumOpt ctorName binds
    else
      return .ctor enumOpt ctorName []
  | .lowerIdent v =>
    let _ ← bump
    return .wildcard (if v == "_" then none else some v)
  | _ => failAt tok "expected pattern"

partial def parseHandle : ParserM Expr := do
  let _ ← expect .kwHandle "'handle'"
  let body ← parseExpr
  let _ ← expect .kwWith "'with'"
  let _ ← expect .lBrace "'{'"
  let mut clauses : List HandlerClause := []
  while (← peek 0).kind != .rBrace && (← peek 0).kind != .eof do
    let effName ← expectUpperIdent "effect name"
    let _ ← expect .dot "'.'"
    let opName ← expectLowerIdent "effect operation name"
    let _ ← expect .lParen "'('"
    let mut params : List String := []
    if !(← eat .rParen) then
      params := [← expectLowerIdent "handler parameter"]
      while ← eat .comma do
        if (← peek 0).kind == .rParen then break
        params := params ++ [← expectLowerIdent "handler parameter"]
      let _ ← expect .rParen "')'"
    let _ ← expect .fatArrow "'=>'"
    let hBody ← parseExpr
    let _ ← eat .comma
    let _ ← eat .semi
    clauses := clauses ++ [.mk effName opName params hBody]
  let _ ← expect .rBrace "'}'"
  return .handleWith body clauses
end

/-! ### Top-level Declarations -/

private partial def parseTypedParams : ParserM (List (String × Option TyExpr)) := do
  let _ ← expect .lParen "'('"
  if ← eat .rParen then
    return []
  let parseOne : ParserM (String × Option TyExpr) := do
    let p ← expectLowerIdent "parameter name"
    let ty ← if ← eat .colon then some <$> parseTyExpr else pure none
    return (p, ty)
  let mut ps := [← parseOne]
  while ← eat .comma do
    if (← peek 0).kind == .rParen then break
    ps := ps ++ [← parseOne]
  let _ ← expect .rParen "')'"
  return ps

private partial def parseEnumDecl (isPub : Bool) : ParserM EnumDecl := do
  let _ ← expect .kwEnum "'enum'"
  let name ← expectUpperIdent "enum name"
  let mut params : List String := []
  if ← eat .lt then
    params := [← expectLowerIdent "type parameter"]
    while ← eat .comma do
      params := params ++ [← expectLowerIdent "type parameter"]
    let _ ← expect .gt "'>'"
  let _ ← expect .lBrace "'{'"
  let mut ctors : List (String × List TyExpr) := []
  while (← peek 0).kind != .rBrace && (← peek 0).kind != .eof do
    let cName ← expectUpperIdent "enum constructor name"
    let mut fields : List TyExpr := []
    if ← eat .lParen then
      if !(← eat .rParen) then
        fields := [← parseTyExpr]
        while ← eat .comma do
          if (← peek 0).kind == .rParen then break
          fields := fields ++ [← parseTyExpr]
        let _ ← expect .rParen "')'"
    let _ ← eat .comma
    let _ ← eat .semi
    ctors := ctors ++ [(cName, fields)]
  let _ ← expect .rBrace "'}'"
  return { isPub, name, params, ctors }

private partial def parseEffectDecl (isPub isExtern : Bool) : ParserM EffectDecl := do
  let _ ← expect .kwEffect "'effect'"
  let name ← expectUpperIdent "effect name"
  let _ ← expect .lBrace "'{'"
  let mut ops : List EffectOpDecl := []
  while (← peek 0).kind != .rBrace && (← peek 0).kind != .eof do
    let _ ← expect .kwFn "'fn' in effect declaration"
    let opName ← expectLowerIdent "operation name"
    let params ← parseTypedParams
    let retTy ← if ← eat .thinArrow then
      let t ← parseTyExpr
      pure (some t)
    else
      pure none
    let _ ← eat .comma
    let _ ← eat .semi
    ops := ops ++ [{ name := opName, params, retTy }]
  let _ ← expect .rBrace "'}'"
  return { isPub, isExtern, name, ops }

private partial def parseTypeAliasDecl (isPub : Bool) : ParserM TypeAliasDecl := do
  let _ ← expect .kwType "'type'"
  let name ← expectUpperIdent "type alias name"
  let mut params : List String := []
  if ← eat .lt then
    params := [← expectLowerIdent "type parameter"]
    while ← eat .comma do
      params := params ++ [← expectLowerIdent "type parameter"]
    let _ ← expect .gt "'>'"
  let _ ← expect .eq "'='"
  let body ← parseTyExpr
  let _ ← eat .semi
  return { isPub, name, params, body }

private partial def parseFnDecl (isPub : Bool) : ParserM FnDecl := do
  let _ ← expect .kwFn "'fn'"
  let name ← expectLowerIdent "function name"
  let params ← parseTypedParams
  let retTy ← if ← eat .thinArrow then
    let t ← parseTyExpr
    let _ ← parseOptEffRow
    pure (some t)
  else
    pure none
  let body ← parseBlock
  return { isPub, name, params, retTy, body }

partial def parseProgram (src : String) : Except String Program := do
  let toks ← tokenize src
  let run : ParserM Program := do
    let mut imports : List String := []
    let mut aliases : List TypeAliasDecl := []
    let mut enums   : List EnumDecl := []
    let mut effects : List EffectDecl := []
    let mut fns     : List FnDecl := []
    while (← peek 0).kind == .kwImport do
      let _ ← bump
      let pTok ← peek 0
      match pTok.kind with
      | .strLit p =>
        let _ ← bump
        let _ ← eat .semi
        imports := imports ++ [p]
      | _ => failAt pTok "expected module path string after 'import'"
    while (← peek 0).kind != .eof do
      let tok ← peek 0
      match tok.kind with
      | .kwImport =>
        failAt tok "'import' declarations must appear at the top of the module"
      | .kwType =>
        aliases := aliases ++ [← parseTypeAliasDecl false]
      | .kwEnum =>
        enums := enums ++ [← parseEnumDecl false]
      | .kwEffect =>
        effects := effects ++ [← parseEffectDecl false false]
      | .kwExtern =>
        let _ ← bump
        let next ← peek 0
        if next.kind == .kwFn then
          failAt next "'extern fn' is forbidden to preserve effect soundness; use 'extern effect Name { ... }' instead"
        effects := effects ++ [← parseEffectDecl false true]
      | .kwPub =>
        let _ ← bump
        let next ← peek 0
        match next.kind with
        | .kwFn     => fns := fns ++ [← parseFnDecl true]
        | .kwType   => aliases := aliases ++ [← parseTypeAliasDecl true]
        | .kwEnum   => enums := enums ++ [← parseEnumDecl true]
        | .kwEffect => effects := effects ++ [← parseEffectDecl true false]
        | .kwExtern =>
          let _ ← bump
          let afterExt ← peek 0
          if afterExt.kind == .kwFn then
            failAt afterExt "'extern fn' is forbidden to preserve effect soundness; use 'pub extern effect Name { ... }' instead"
          effects := effects ++ [← parseEffectDecl true true]
        | _ => failAt next "expected 'fn', 'enum', 'type', 'effect', or 'extern effect' after 'pub'"
      | .kwFn =>
        fns := fns ++ [← parseFnDecl false]
      | _ => failAt tok "expected top-level declaration ('pub', 'fn', 'enum', 'effect', 'extern effect', or 'type')"
    return { imports, typeAliases := aliases, enums, effects, fns }
  let (prog, _) ← run.run { toks }
  return prog

end Rowa
