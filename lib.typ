// Shared preamble for every note: page style, math helpers and theorem-like environments.
// A note starts with
//   #import "/lib.typ": *
//   #show: note
// and is compiled from the repo root (`pixi run compile <note>`), so that `/lib.typ` resolves.

#import "@preview/physica:0.9.7"
#let hfrac(a, b) = math.frac(a, b, style: "horizontal")
#let sfrac(a, b) = math.frac(a, b, style: "skewed")

// Theorem-like environments.
// Each kind is a distinct figure kind, so each gets its own independent counter.
// `emph` controls whether the statement is italicized.
#let env-kinds = (
  definition: (supplement: [Definition], emph: false),
  lemma: (supplement: [Lemma], emph: true),
  proposition: (supplement: [Proposition], emph: true),
  theorem: (supplement: [Theorem], emph: true),
  corollary: (supplement: [Corollary], emph: true),
  remark: (supplement: [Remark], emph: false),
)

// Proof display: "footnote" or "inline". Applies to all subsequent blocks:
//   #proof-mode.update("inline")
// Individual blocks can override this with `proof-style: "inline"` (or "footnote").
#let proof-mode = state("proof-mode", "footnote")
#let todo = text(fill: red)[*TODO*]

#let theorem-envs(doc) = {
  show figure: it => if type(it.kind) == str and it.kind in env-kinds {
    set align(start)
    rect(width: 100%, it.caption)
  } else { it }
  show figure.caption: it => if type(it.kind) == str and it.kind in env-kinds [
    #set text(size: 10pt)
    *#it.supplement #context it.counter.display(it.numbering).* #it.body
  ] else { it }
  doc
}

#let env(kind) = (statement, title: none, proof: none, proof-style: auto) => figure(
  kind: kind,
  supplement: env-kinds.at(kind).supplement,
  caption: context {
    set math.equation(numbering: none)
    let body = if env-kinds.at(kind).emph { emph(statement) } else { statement }
    let mode = if proof-style == auto { proof-mode.get() } else { proof-style }
    if title != none [_*#title.*_]
    if proof != none and mode == "footnote" { footnote[#set math.equation(numbering: none); _Proof:_ #proof] }
    [ ]
    body
    if proof != none and mode == "inline" [
      #parbreak()
      _Proof._ #proof #h(1fr) $square$
    ]
  },
  [],
)

#let definition = env("definition")
#let lemma = env("lemma")
#let proposition = env("proposition")
#let theorem = env("theorem")
#let corollary = env("corollary")
#let remark = env("remark")

// The document-wide show rule: apply with `#show: note`.
#let note(doc) = {
  set par(justify: true)
  show link: underline
  set math.equation(numbering: "(1)", number-align: bottom)
  show: theorem-envs
  doc
}
