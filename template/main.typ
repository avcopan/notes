#import "/lib.typ": *
#show: note



$
a + b - c
$

// To show all subsequent proofs inline instead of as footnotes:
// #proof-mode.update("inline")

#definition(
  [
    Here is some text defining something.
    $
    a + b = c
    $
  ],
  title: "My Definition",
) <def:example>

#proposition(
  [
    $
    a + b = c
    $
  ],
  title: "My Proposition",
  proof: [
    My proof here
  ],
) <prop:example>

#theorem(
  [
    Here is some text.
    $
    a + b = c
    $
  ],
  title: "My Theorem",
  proof: [
    My inline proof here
  ],
  proof-style: "inline",
) <thm:example>

This is seen in @def:example, @prop:example, and @thm:example[].
