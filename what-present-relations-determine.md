# What Present Relations Determine

*Hidden Histories, Recoverability, and Prediction*

**Serdar Yaman** · [ORCID 0009-0005-8060-5126](https://orcid.org/0009-0005-8060-5126)

The Mathematics of Relational Organisation · Volume I · Review edition · December 2026

© 2026 Serdar Yaman. All rights reserved.

Manuscript DOI [10.5281/zenodo.25184162](https://doi.org/10.5281/zenodo.25184162)

## Abstract

A receiver has just changed from blue to red. Was its previous change from red to blue? Some encounters leave the colour unchanged, and the order of the encounters may be hidden. We ask when the present alone settles this question and when it tells us what colour the receiver will hold next.

Require a deterministic rule for pairs of colours to use both inputs and respect every renaming. These requirements force three colours and a unique rule. Equal inputs keep their colour and unequal inputs give the third. For reversible steps on a finite set we give a local test for recognising a return across any number of unchanged visits. In the linear case we show which comparisons to make, in what order, and how many independent measurements of the present are necessary.

On one network we keep the present and the number of contacts along each arrow fixed. Four choices of the permitted routes give four outcomes. The reader can settle both questions, either one alone, or neither. Yet for permutations on a finite set, a prediction that holds after **every** number of attempts, however the routes are switched, also settles the past. At a change it determines the colour held before the preceding change.

## 1. Has the receiver returned?

Read just the shaded part of Figure 1.1. Can you tell in which row the receiver has **returned** to the colour it held before the preceding change?

![Red, blue, red is a return. Green, blue, red has the same ending without a return.](figures/return.png)

*Figure 1.1. Both histories end with the change from blue to red. The earlier form decides whether the receiver has returned. Repeated visits without a change are omitted.*

Uncover the first column. In the upper row the receiver held red before it changed to blue. In the lower row it held green. Only the upper row is a return.

Insert ten more blue visits in either row. The answer stays the same. Now put a red visit at the very beginning of the lower row. Red has occurred before, yet the answer is still no. What matters is the form held just before the preceding **change**.

Imagine a reader who can inspect everyone in the network now. Perhaps another participant still holds the missing colour. What would make that a reliable record? And if the reader can tell us what will happen next, how much of the past does that settle?

### 1.1. Scope of the question

**Axiom A0 (Existence).** *Something exists.* Given a domain $X$ of candidates and a predicate $E$ meaning “is actual”, we write $\exists x\in X\,E(x)$. This is the sole unconditional premise about existence. A nonempty domain on which $E$ is everywhere false would fail it.

The example assumes much more. We can distinguish forms, compare them across encounters and put the encounters in order. A0 alone supplies none of this. Appendix A records the precise limits. Here we specify the alternatives the reader must allow and ask whether every alternative compatible with a report gives the same answer.

### 1.2. The argument of this volume

**What does a report settle?** In §2 a report settles a question when all histories giving that report agree on the answer. For permutations on a finite set, agreement at every future depth implies agreement at every past depth under matching reports.

**Why three forms?** In §3 we set the colours aside and ask for a response that uses both inputs and is unchanged in meaning by every renaming. These requirements single out three forms.

**How far back must we look?** In §§4–5 each unchanged visit sends us one step further back. A local equation replaces this search. Linear algebra then bounds the search and gives the least number of measurements a reader needs.

**Can the network itself carry the answer?** In §§6–8 a third participant can hold the missing form. We follow its value through ten contacts, then change the permitted orders to separate recall from prediction. Section 9 returns to the limits of the conclusion.

## 2. Distinctions made by relations

### 2.1. Continuation and composition

An unchanged blue reading can hide how many encounters have taken place. Does that number matter? Suppose runs of one to four encounters are allowed and longer runs are forbidden. After two or three blue readings, one more is possible in either case. Two more are possible only in the first. Even an unchanging colour can therefore leave a reader with something to remember.

Write $P(n)$ for admissibility of a run of $n$ encounters of one kind. Assume that shortening an admissible run preserves admissibility. A **contrast** is a pair of distinct admissible positive lengths $i,j$ for which some positive continuation $k$ makes exactly one of $P(i+k),P(j+k)$ true.

**Theorem 2.1 (A single kind of encounter).** A contrast exists exactly when $P(2)$ holds and some length is forbidden. In that case there is a last admissible length $b$. Every two lengths $1\le i<j\le b$ are first separated at $k=b+1-j$. A record predicting every continuation must distinguish all $b$ occupied lengths.

**Proof.** With no forbidden length all continuations agree. Without $P(2)$ there is at most one occupied length. Otherwise subtract one from the least forbidden length. Downward closure makes $P(n)$ equivalent to $n\le b$. At the stated continuation $j$ first crosses the boundary while $i$ stays within it. Equal records would predict equal answers there. The length itself suffices. $\square$

Both lengths in the theorem must be positive. If we admitted the empty run, the rule $P(n)\iff n\le1$ would already separate lengths zero and one by a single further encounter.

Length was enough to describe a run of one kind. When encounters come in different kinds, which can be joined? Let $C(x,y)$ say that occurrence $y$ can follow occurrence $x$. The data here are a **complete** table of possible joins. Write $F_x=\{y:C(x,y)\}$. Call the table rectangular if

$$
 C(x,u)\land C(y,u)\land C(x,v)\ \Longrightarrow\ C(y,v).
$$

**Theorem 2.2 (Roles from joins).** A representation $C(x,y)\iff t(x)=s(y)$ implies rectangularity. Conversely, if every occurrence has a predecessor, rectangularity gives such a representation with $t(x)=F_x$. If every occurrence has a successor, every equality representation satisfies $t(x)=t(y)\iff F_x=F_y$.

**Proof.** Equality fills the fourth corner. Under rectangularity any two rows sharing a successor coincide, by applying the rule in both directions. Choose a predecessor of $y$ and take its row as $s(y)$. This choice gives the required equivalence. Finally, equal targets yield equal rows. Equal nonempty rows share a successor, forcing equal targets. $\square$

The rectangle condition is the classical difunctional relation condition [1]. A row here is a role in a composition table. Assigning the role to a persisting physical bearer requires additional information.

### 2.2. A present answer and a continuing record

In Figure 1.1 let the report be the last two different colours in order. Both rows report blue followed by red. Asking whether the last change was a return gives two different answers. If we add the preceding colour to the report, a single comparison with red settles the question. This is the simplest test we shall use throughout the volume.

Let $H$ be the set of possibilities, $O:H\to Z$ the information available, and $q:H\to Y$ the question. Write $O\succeq q$ if

$$
 O(h)=O(k)\ \Longrightarrow\ q(h)=q(k).
$$

The set of histories reporting $z$ is the **fibre** $O^{-1}(z)$. A **decoder** takes a report to an answer. We ask only for its values on reports that occur.

A pair violating this implication rules out every decoder using only $O$. It also defeats any report obtained by processing $O$ on the same domain. If $O(h)=O(k)$, then $f(O(h))=f(O(k))$ for every function $f$. Restricting the admitted possibilities is different. Removing one of the two inputs can restore a decoder, as the restriction in §7.2 illustrates.

There is a second task. Once the report gives the right answer today, can we keep it up to date using only what we are told at each step? Keep the last three colours after removing consecutive repetitions. When a new colour arrives, drop the oldest and append the new one. When the same colour arrives, leave the record alone. A signal that merely announces a visit need not tell us which update to make.

<!-- keep 17 lines -->

**Theorem 2.3 (Recovery and renewal).** There is a function on the image of $O$ recovering $q$ exactly when $O\succeq q$. Now take $H$ to be a state space, with total steps $T_i$ for $i\in I$. A **word** $w=i_1\cdots i_n$ lists the steps in the order in which they occur, so $T_w=T_{i_n}\cdots T_{i_1}$. Call the initial state $x$ the launch. Its **response profile** gives the answer after each possible word,

$$
 \rho(x)(w)=q(T_w x),\qquad T_{\varnothing}x=x.
$$

Suppose each step reports a label $a(i)$. Extend $a$ letter by letter to words. All finite words are permitted. A record $R$ initialised by $O$ tracks $q$ from the reported labels if $O\succeq R\succeq q$ and equal records followed by equally labelled steps give equal new records. The following conditions are equivalent.

1. Equal initial observations and equal reported words imply equal answers.
2. The observation determines the profile, and each hidden choice preserves agreement through every suffix. Explicitly,
   $$
   O\succeq\rho,\qquad a(i)=a(j)\ \Longrightarrow\ \rho(T_i x)=\rho(T_j x)\quad\text{for all }x.
   $$
3. A tracking record initialised by $O$ exists.

The profile itself works whenever these conditions hold, and every such record determines it. With the full step reported, the second test is automatic.

**Proof.** A decoder gives agreement on each fibre. Conversely evaluate $q$ at a representative of each observation. Agreement makes the answer independent of that choice.

**From answers to profiles.** In (1) take the same word on two possible launches. This gives $O\succeq\rho$. Then take the words $iw,jw$ at a single launch for every suffix $w$, with $a(i)=a(j)$. This gives the second test in (2).

**From profiles to records.** The empty word reads $q$ from the profile. Prefixing $i$ gives the new profile since $\rho(T_i x)(w)=\rho(x)(iw)$. The second test in (2) makes the update independent of which representative of the label we choose. This proves (3).

**From records to answers.** Starting from equal observations, induct on the reported word. The records, and hence the answers, agree at each step. This proves (1). In particular two equal records agree on every fixed word, so each tracking record determines the profile. $\square$

The same argument applies when an unreported realisation $j$ changes the state domain to $H_j$. Apply the first assertion to all pairs $(j,x)$ with $x\in H_j$. A common decoder exists exactly when the answers agree whenever the reports agree, within and across domains. Replacing $q$ by an injective function of $q$ leaves this test unchanged.

**Corollary 2.4 (When the route can be forgotten).** For every state, all words of equal length give equal final answers if and only if $\rho(T_i x)=\rho(T_j x)$ for every $x,i,j$.

**Proof.** Take the initial observation to be the full state and give every step the same label. Equality of reported words is precisely equality of lengths. Apply Theorem 2.3. $\square$

The profile is the familiar equivalence by future behaviour in automata theory [2]. If the report gives only $a(i)$, the update must work for every move with that label. A mathematical profile can be infinite. Its existence makes no claim about the resources of a receiver.

### 2.3. Which questions survive an unreported choice?

The profile construction starts with $q$. We can reverse the order and start with the steps alone. Admit every finite word. Let $\sim$ be the least equivalence containing

$$
 T_s x\sim T_t x\qquad (|s|=|t|).
$$

Include every starting state $x$. Two endpoints need not share a starting state directly to become equivalent. Chains of such pairs count as well.

**Theorem 2.5 (All common questions).** Each step induces the same map on $H/{\sim}$. A question has the same value after all equal-length continuations of each present exactly when it factors through $x\mapsto[x]$. No finiteness or reversibility is needed.

**Proof.** Words act from left to right, so $T_i(T_s x)=T_{si}x$. Appending $i$ to both $s$ and $t$ preserves equality of lengths. Thus $T_i$ preserves every generating pair and hence the equivalence closure. The induced maps agree because the one-letter alternatives are themselves generating pairs. An answer independent of the word at each length agrees across every generator. It therefore defines a function on classes. Conversely, a function on classes agrees across each pair by construction. Corollary 2.4 gives the equivalent profile test. $\square$

This quotient keeps every question robust to the missing labels. The profile in Theorem 2.3 keeps just enough to track one specified question with the labels available. The two summaries can differ even when both are finite.

**Proposition 2.6 (What can be run backwards).** Suppose $H$ is finite and each $T_i$ is a permutation. Equality of profiles is preserved by each inverse. The previous profile is determined by the present profile alone, with the last letter unreported, exactly when all the induced forward permutations on profiles agree.

**Proof.** Prefixing a letter gives forward stability. For any pair $x,y$ some positive power of the same permutation fixes both, by a collision on the finite set of pairs and cancellation. Its inverse on the pair is therefore a nonnegative power. This proves backward stability. Inverses on classes agree precisely when the forward maps do. $\square$

For a single repeated law the entire future of the specified readings thus determines their past. If readings occur only on a given subset, delete the other points from each permutation cycle. The resulting visit map on that subset is again a permutation. A hidden law held fixed can be included as a constant coordinate. A switch during a deleted interval is a different problem, as §6 shows.

Proposition 2.6 asks for a previous profile on the whole set of classes. Suppose instead that we start from the two rows of a comparison like Figure 1.1. If we cannot tell the rows apart by any future experiment, can we tell them apart by looking backwards? We must specify what a matching experiment means in each direction.

<!-- keep 23 lines -->

**Theorem 2.7 (Agreement in both directions).** Let $H$ be finite, the $T_i$ permutations, $a$ the label of a move and $q$ any question. Admit all finite words, including the empty word. Write $R_+(x,y)$ if

$$
 a(u)=a(v)\ \Longrightarrow\ q(T_u x)=q(T_v y)
 \qquad\text{for all words }u,v.
$$

Define $R_-$ by using $T_i^{-1}$ in place of each $T_i$. In a backward word the first letter names the first move taken backwards. For any $x,y$,

$$
 R_+(x,y)\quad\Longleftrightarrow\quad R_-(x,y).
$$

In particular the equivalence holds on every fibre of an initial observation $O$.

**Proof.** Fix letters $i,j$ with $a(i)=a(j)$. Prefix them to any two equally reported words. This shows that the permutation $(x,y)\mapsto(T_i x,T_j y)$ of $H^2$ carries $R_+$ into itself. Its restriction to this finite relation is injective, hence onto. The inverse product therefore preserves $R_+$ too.

Starting from a pair in $R_+$, apply this inverse argument to successive letters of two equally reported backward words. The final pair still belongs to $R_+$. Taking the empty word on both sides gives equality of the final answers. This proves $R_-$. Interchanging each permutation with its inverse proves the converse. $\square$

With a single common label the report of a word gives just its length. In this case agreement at each future depth entails agreement at each past depth, even at a single launch $x=y$. With more informative labels the comparison in the past still requires matching reports. We shall use the single-label case in §8.

### 2.4. A division and its local evidence

The return question also depends on **who sees the contacts**. Suppose a reader at two roles hears every arrival and departure there. Can that reader even tell whether a particular arrival came from outside the group to which the roles belong? We first need a rule for identifying the group.

Let $V$ be the roles and $E\subseteq V\times V$ the set of directed links, ignoring multiplicity. For $S\subset V$ write $\bar S=V\setminus S$ and form the two crossing relations

$$
 D_{\rm out}=E\cap(S\times\bar S),\qquad
 D_{\rm in}=E\cap(\bar S\times S).
$$

A division passes if both sides have at least two roles and, **in each direction separately**, the links use every combination of their sources and targets. Equivalently a single intermediary suffices for each direction. Its incoming and outgoing sets $A,B$ give $D=A\times B$. This is the directed split condition [3, §2.3].

**Proposition 2.8 (Whose information identifies the division).** For either crossing relation $D$ the test is equivalent to requiring $D(i,l)$ whenever $D(i,j)$ and $D(k,l)$ hold. Complete incident data at a proposed side, including absences, suffice to test that side and all its subsets. Even the complete timed contact record of two roles can fail to decide whether a particular arrival crosses the unique passing division.

<!-- keep 6 lines -->

**Proof.** Take $A$ and $B$ to be the occupied rows and columns of $D$. The stated condition fills every pair of occupied endpoints. The converse follows by substitution. Every crossing of a subset of $S$ has an endpoint in $S$, so the incident data suffice even to check minimality among eligible subsets.

<!-- keep 22 lines -->

**Two views of one arrival.** Follow the arrow $\mathsf e\to\mathsf u$ in Figure 2.1. The only change to the graph is where $\mathsf d$ attaches. On the left every link across the shaded boundary touches $\mathsf e$. On the right every such link touches $\mathsf w$. In either direction only one endpoint on the shaded side is used, so each division passes.

![Two directed graphs differ only in whether d is joined both ways to e or to w. The arrow from e to u crosses the shaded pair only in the first graph.](figures/divisions.png)

*Figure 2.1. The shaded pair is the smaller side of the unique division. The heavy arrow is the same arrival in both graphs. Roles u and v see the same incident links.*

To match the timing as well, start with the same list of sources $\mathsf{e,u,v,w,e,u,w,e,u,e}$. Append one of the triples below and close at $\mathsf e$. Each source contacts the next. A reader at $\mathsf u,\mathsf v$ sees the link at each incident step and a blank otherwise. All four links from the last common $\mathsf e$ back to $\mathsf e$ are blank in every row.

| Appended sources | Passing smaller side | Arrival $\mathsf e\to\mathsf u$ |
|---|---|---|
| $\mathsf{w,e,d}$ | $\{\mathsf d,\mathsf e\}$ | crossing |
| $\mathsf{w,d,w}$ | $\{\mathsf w,\mathsf d\}$ | internal |
| $\mathsf{d,w,d}$ | none | no division |

**Checking uniqueness.** With five roles the smaller side is a pair. For each of the ten pairs, count the distinct sources, targets and links of each crossing relation. Keep the pair precisely when the link count is the product of the other two counts in **both** directions. For example, $\{\mathsf u,\mathsf v\}$ sends $\mathsf u\to\mathsf e$ and $\mathsf v\to\mathsf w$ but lacks $\mathsf v\to\mathsf e$. It fails in all three rows. Applying the same count to the remaining pairs gives the middle column.

All three periodic records agree even with every blank retained. The same memory update starting from equal memory therefore gives equal states throughout. $\square$

So even an exact record at two roles can leave open which interactions crossed a division. In the return problem we shall first grant a reader the whole present, then ask which parts it really needs.

## 3. A response with no preferred form

When red meets blue, what could force the answer to be green? Ask for a rule in which the names of the forms play no part and neither input is dispensable.

Let $S$ be a set of possible forms. Supply one total deterministic response $m:S\times S\to S$. Assume that renaming all forms by **any** permutation $\sigma$ preserves the law,

$$
 m(\sigma a,\sigma b)=\sigma m(a,b).
$$

Require both arguments to matter. Some change of the first argument at fixed second changes the output, and some change of the second at fixed first does so. These are two existential tests. No symmetry between the argument positions is assumed.

**Theorem 3.1 (Classification of the response).** Exactly three forms are possible. Equal inputs return that form. Unequal inputs return the unique remaining form. Conversely the law

$$
 m(a,b)=-a-b \qquad\text{on } K=\mathbb F_3
$$

satisfies the hypotheses.

**Proof.** Any ordered pair of distinct forms can be sent to any other by at most two transpositions. First place the first entry, then place the second while fixing the first. Either move can be unnecessary. If one unequal pair returns its first input, all unequal pairs do. If every diagonal is fixed this ignores the second input. If some $m(t,t)\ne t$, transport the pair $(t,m(t,t))$ to any unequal pair $(y,x)$. Then $m(y,y)=x$ for every $x\ne y$, while $m(x,y)=x$ on these same pairs. Hence $m(x,y)=m(y,y)$ for all $x,y$, including the diagonal. This ignores the first input even when there are just two forms. Both alternatives contradict dependence. Exchanging the argument positions excludes the second input in the same way.

An output outside the inputs must be the only remaining element, since swapping it with another remaining element fixes both inputs. Dependence supplies an unequal pair. That pair therefore gives exactly three forms. A diagonal output different from its input could now be moved while fixing the input, a contradiction. The displayed operation has precisely these cases and both inputs matter. $\square$

Label red, blue and green by $0,1,2$. Then $m(0,1)=2$ while $m(1,1)=1$. Arithmetic from here on is modulo three, so $2=-1$. The operation on $K$ is the three-element instance of the affine Steiner quasigroup [4, §1.2]. Here it is the requirement of invariance under every renaming, together with dependence on both inputs, that forces it.

**Proposition 3.2 (Comparison by two encounters).** The law is symmetric. Each map $m(a,-)$ is an involution, and

$$
 m(a,m(b,r))=m(m(a,b),m(a,r)),\qquad
 m(b,m(a,r))=r\ \Longleftrightarrow\ a=b.
$$

If a contact keeps its source $a$ fixed and a score in an additive group satisfies $v(a)+v(r)=v(a)+v(m(a,r))$ for every pair, $v$ is constant.

**Proof.** The cases in Theorem 3.1 give symmetry and involutivity. Apply covariance to the permutation $m(a,-)$. Undo the second encounter and use injectivity in the first argument for the comparison. The source $m(y,x)$ sends any $x$ to $y$. Cancelling its score gives $v(x)=v(y)$. $\square$

The arithmetic is a coordinate choice for the three forms. Later sections **supply** matching across roles, a retained source and specified contact orders. Those choices carry content beyond the classification. The comparison identity describes the resulting form. Detecting that it agrees with an earlier one remains a separate question.

## 4. What counts as a return

Return to the two rows of Figure 1.1, with red $0$, blue $1$ and green $2$. Both end with the change $1\to0$, of increment $-1$. In the upper row the preceding increment is $+1$. In the lower it is $-1$. Only the upper pair of increments sums to zero. Repeated blue visits insert zeros between the two increments. The problem is to find the first **nonzero** one going back.

Let $X$ now denote a configuration space. At a visit the receiver holds $e(x)\in K=\mathbb F_3$. Each permitted route $i$ gives a predecessor map $B_i:X\to X$. Every route is allowed at every visit, independently of earlier choices. No route label is included in the present observation. This is a model of arbitrary switching. A route chosen once and then kept fixed would give a different set of histories.

Assume first that there is a common increment $L:X\to K$, calibrated by

$$
 L(x)=e(x)-e(B_i x)\qquad\text{for every }i,x. \tag{1}
$$

We call the current visit *live* if $L(x)\ne0$ and *silent* otherwise. A visit is a position in the supplied history. The receiver need not detect silence or count visits.

Start strictly before $x$ and move backwards. Stop at the first live visit. Let $P(x,p)$ mean that some such finite path encounters increment $p$ there. Equivalently, $P$ is generated by two rules, with $y=B_i x$.

1. If $L(y)\ne0$, infer $P(x,L(y))$.
2. If $L(y)=0$ and $P(y,p)$ already has a finite derivation, infer $P(x,p)$.

Separately let $H(x,v)$ mean that the form held **before** that earlier change could have been $v$. Inspect $e(y)$ and $e(B_jy)$. If they differ, take $v=e(B_jy)$. If equal, continue at $y$. Again a finite witness is required. Equation (1) makes the form immediately before $y$ independent of the candidate $j$.

**Proposition 4.1 (Historical meaning).** For a nonempty route family satisfying (1), $H(x,v)$ implies $P(x,e(x)-L(x)-v)$ and $P(x,p)$ implies $H(x,e(x)-L(x)-p)$. In particular,

$$
 H(x,e(x))\quad\Longleftrightarrow\quad P(x,-L(x)).
$$

**Proof.** At an earlier live visit subtract its increment from its held form. Across each intervening silent visit the held form is unchanged. Induction on either finite witness gives the two translations. In the reverse direction use any permitted predecessor to read the form before the earlier live visit. $\square$

<!-- keep 8 lines -->

The last equivalence concerns a **possible** return. To know the answer requires agreement across all compatible pasts. Define exact recall by

$$
 \exists A:X\to\mathrm{Prop},\quad
 \forall x,p,\quad L(x)\ne0\ \land\ P(x,p)
 \ \Longrightarrow\ [A(x)\ \longleftrightarrow\ p+L(x)=0]. \tag{2}
$$

The answer is required only on live visits with a preceding change. A history consisting solely of silence supplies no witness.

### 4.1. A local equation for an unbounded past

For the next result it suffices to supply $L$. Equation (1) is needed to interpret the signed question as a return of forms. Imagine writing a value beside each state. A live predecessor supplies its own increment. A silent predecessor passes on the value written beside it. A **certificate** is a single function $d:X\to K$ satisfying, for **every** incoming edge $y=B_i x$,

$$
 d(x)=
 \begin{cases}
 L(y),&L(y)\ne0,\\
 d(y),&L(y)=0 .
 \end{cases} \tag{3}
$$

**Theorem 4.2 (Exact certificate).** Let $X$ be finite and $L:X\to K=\mathbb F_3$. Suppose each $B_i:X\to X$ is bijective. The following conditions are equivalent.

1. Exact recall holds.
2. At each $x$ all finite witnesses $P(x,p)$ give the same $p$.
3. There exists a function satisfying (3).

Every such function equals $p$ on every witnessed history. No linearity is required.

**Proof. Recall forces uniqueness.** Call a state conflicted if it has two distinct witnessed increments. Both are nonzero. This is where the size of $K$ matters. At a live state the only two nonzero possibilities are $L(x)$ and $-L(x)$. Exactly one cancels the current increment. The same answer cannot work for both witnesses, so every conflict must be silent.

If $B_i x$ is conflicted, the silent rule carries both witnesses to $x$. The conflict set is therefore closed under $B_i^{-1}$. On a finite set a permutation mapping a subset into itself maps it onto itself. Hence the conflict set is closed under $B_i$ as well. Starting from a conflict, follow a finite witness backwards. Its live endpoint would be conflicted, a contradiction.

**Constructing the certificate.** Suppose witnesses agree. Give $d(x)$ their common value where one exists and zero elsewhere. If $y=B_i x$ is live, the first rule proves (3). If it is silent and has a witness, use the second rule. For the remaining case, the set of states having any witness is closed under $B_i^{-1}$ by the two rules. Finiteness makes it closed under $B_i$. Thus if $y$ has no witness, neither does $x$.

**The certificate gives recall.** Induction on a finite witness gives $d(x)=p$ from (3). Use $d(x)+L(x)=0$ as the test in (2). $\square$

Over $\mathbb F_5$ the local argument would fail. With current increment $1$, earlier increments $1$ and $2$ both give the answer “no”. The bit alone would no longer separate those two increments.

A loop of silent edges can leave (3) underdetermined. The last argument starts with an actual nonzero edge and uses only finitely many applications of the silent rule. No loop can certify its own occurrence.

**Example 4.3 (Why finiteness matters).** There is an infinite calibrated system of permutations with exact recall and no function satisfying (3).

**Proof.** Take $X=\mathbb Z\times\{1,-1\}$. At a negative level $n$ let $e(n,s)=(n+1)s$ in $K$. At every other level let $e(n,s)=0$. Both predecessor maps lower $n$ by one. The first keeps $s$ fixed. The second reverses $s$ only when leaving level zero. Both are bijective. Since $e(-1,s)=0$ for both signs, (1) gives the same increment for either predecessor,

$$
 L(n,s)=\begin{cases}s,&n<0,\\0,&n\ge0.\end{cases}
$$

At every live visit the immediately preceding increment is also $s$, so the constant answer “no” is correct because $2s\ne0$. At level zero the two live predecessors have opposite increments. Equation (3) would require both values at the same silent state. $\square$

Here the conflicts lie on the nonnegative levels. Moving up preserves that set, while moving down from zero leaves it. This is precisely where the finite argument in Theorem 4.2 would have reversed the implication.

## 5. Ordered tests for hidden switching

The certificate in §4 has one unknown value for every state. In a space of dimension $m$ that means $3^m$ values. Can we decide whether it exists by comparing only a few linear functions?

Follow one permitted route backwards as a reference. Compare the other routes with it at the nearest visit. Where the reference gives a nonzero increment, the search ends. Only the states where it gives zero need a second comparison. Iterating this idea gives a decreasing sequence of subspaces.

Let $X$ be a finite-dimensional vector space over $K=\mathbb F_3$, with every assignment admitted. Let $L$ be linear and each $B_i$ invertible and linear. Choose any one permitted route $a$ as a reference, and put $B=B_a$. Define

$$
 g_n(z)=L(B^n z),\qquad Q_n=\bigcap_{0\le k<n}\ker g_k,\qquad Q_0=X.
$$

Thus $Q_n$ consists of starting points $z$ at which the first $n$ readings along the reference route are silent. The next test leaves $Q_n$ unchanged exactly when $Q_n\subseteq\ker g_n$.

Choose $r$ with $Q_r\subseteq\ker g_r$. For $z\in X$ let $S_r(z)$ be the first nonzero term of $g_0(z),\ldots,g_{r-1}(z)$, with value zero if there is none. To search strictly before $x$ start at $Bx$.

**Lemma 5.1 (Stopping bound).** Such an $r$ exists with $0\le r\le\dim_K X$.

**Proof.** Until the condition holds, $Q_{n+1}$ is a proper subspace of $Q_n$. Each strict inclusion costs at least one dimension. This also covers $L=0$, where $r=0$ suffices. $\square$

<!-- keep 22 lines -->

**A three-dimensional example.** Take $x=(a,b,c)$ over $\mathbb F_3$ with $Lx=a$. We treat tuples as column vectors in matrix products. Consider the two predecessor matrices

$$
 B=\begin{pmatrix}0&1&0\\0&0&1\\-1&0&0\end{pmatrix},
 \qquad
 C=\begin{pmatrix}0&1&0\\0&1&1\\-1&-1&0\end{pmatrix}.
$$

Both are invertible. Their outputs are $(b,c,-a)$ and $(b,c+b,-a-b)$ respectively. Both satisfy (1) with $e(x)=-(a+b+c)$, since the sum of the output coordinates is $b+c-a$ in either case.

Take $B$ as reference. The rows $g_0,g_1,g_2,g_3$ read $a,b,c,-a$. Thus

$$
 Q_0=K^3\supsetneq Q_1=\{a=0\}\supsetneq
 Q_2=\{a=b=0\}\supsetneq Q_3=\{0\}.
$$

The first stop is $r=3$. To look **before** $x$, start with $Bx$ or $Cx$, then continue by $B$. Here is the entire comparison.

| Reading | From $Bx$ | From $Cx$ | When to compare |
|---|:---:|:---:|---|
| $g_0$ | $b$ | $b$ | always |
| $g_1$ | $c$ | $c+b$ | $b=0$ |
| $g_2$ | $-a$ | $-a-b$ | $b=c=0$ |

At $(1,1,0)$ the second readings are $0$ and $1$. The first reading was already $1$ in both columns, so the difference cannot affect recall. At $(1,0,-1)$ that second comparison matters. Both columns now give $-1$, which cancels the current $1$. Why does checking a single alternative first step suffice when the route can change **at every step**?

**Theorem 5.2 (Ordered switching criterion).** For invertible linear predecessors and a linear increment on the full space, exact recall holds if and only if, for every $n<r$ and every route $i$,

$$
 \boxed{\quad Bx\in Q_n\ \Longrightarrow\
            g_n(B_i x)=g_n(Bx)\quad\text{for every }x.\quad} \tag{4}
$$

When the tests pass, $d(x)=S_r(Bx)$ satisfies (3). For a finite menu this gives a finite test. Each stage compares two linear forms restricted to the subspace $B^{-1}Q_n$.

**Proof. Sufficiency.** On any state the two lists starting at $Bx$ and $B_i x$ agree up to and including their first nonzero entry, or are both silent through the tested prefix. Thus $S_r(Bx)=S_r(B_i x)$. The stopping condition makes $S_{r+1}(z)=S_r(z)$ for every $z$. Expand $S_{r+1}(B_i x)$ at its first entry. If live it gives $L(B_i x)$. Otherwise it gives $S_r(B(B_i x))=d(B_i x)$. This is (3).

**Necessity.** Assume exact recall. By Theorem 4.2 every finite witness at a state gives the same previous increment. We prove (4) at every depth by induction, without using a stopping bound.

**Recovering the silent prefix.** Suppose all earlier comparisons are known. Then $Bx\in Q_n$ if and only if $B_i x\in Q_n$. For the reverse direction recover each zero of the reference prefix in order, using the earlier comparisons as soon as their own zero prefixes have been established. On $U=B^{-1}Q_n$ put $f(x)=g_n(B_i x)$ and $g(x)=g_n(Bx)$.

<!-- keep 6 lines -->

**Comparing two live readings.** Where both values are nonzero they agree. Indeed, take one step by $i$ or $a$ and then $n$ reference steps. All nearer increments vanish, so these are two witnesses at $x$. Also $B_i$ and $B$ both carry $U$ onto $Q_n$. Hence either both rows vanish identically on $U$, or each is nonzero somewhere on $U$.

<!-- keep 10 lines -->

**Extending equality to the zeros.** In the second case choose $w\in U$ with both values nonzero. If separate nonzero witnesses fail individually, their sum works. Write $s=f(w)=g(w)\ne0$. For any $z\in U$ consider

$$
 z,\quad z+w,\quad z+w+w.
$$

Each row vanishes at only one of the three positions. At some position both are nonzero and equal. Cancel the common multiple of $s$ to obtain $f(z)=g(z)$. This finishes the induction. $\square$

In the example, each first step gives the same value of the certificate. Equation (3) then allows another free choice after a silence. This explains why the two columns cover arbitrarily many switches. Any permitted route can serve as reference.

To see a failure, replace $C$ by the invertible map $(a,b,c)\mapsto(b,-c,-a-c)$. The same held form still satisfies (1). At $(1,0,1)$ the first reading is zero on either path. The second is now $1$ along the reference path and $-1$ along the alternative followed by $B$. These give opposite return answers.

**Corollary 5.3 (Every horizon and a restricted reader).** Under the hypotheses of Theorem 5.2, suppose (4) passes. On any finite backwards word, the first nonzero earlier increment, with zero for a fully silent prefix, agrees with the reference scan of the same length. For every live $x$, $S_r(Bx)$ has an actual finite witness. A reader using only $O(x)$ can answer (2) exactly if and only if for every pair of live states with $O(x)=O(y)$,

$$
 [S_r(Bx)+L(x)=0]\ \longleftrightarrow\ [S_r(By)+L(y)=0].
$$

**Proof.** Necessity in Theorem 5.2 gives the comparisons to every depth. Induct on the word starting with its most recent edge. Replace the tail by its reference scan and use the ordered comparisons on the first edge.

For the witness, $B$ maps $Q_r$ into itself by the stopping condition. Finiteness and invertibility make the inclusion an equality. A live $x$ cannot have $Bx\in Q_r$. The first nonzero reference term supplies a finite path. The fibre condition now follows by applying the proposed reader to these witnesses. Conversely declare a reading positive if some live representative satisfies the displayed test. By (3) this is correct on every required history. $\square$

Functional observability asks which targets can be recovered [5]. Related tests deal with hidden modes [6] and finite fields [7]. Here the reader may know the whole present. The unknowns are the route and the depth of the preceding nonzero change.

### 5.1. The least linear information for a return

The answer is one bit. Could a reader always obtain it by measuring one linear combination? In the example the first nonzero entry of $b,c,-a$ decides the answer by comparison with $-a$. The relevant entry depends on which earlier ones vanish.

Corollary 5.3 tests a proposed reader. Which linear data must **any** successful reader have? Take one recurring invertible linear law with backward step $B$ and $L\ne0$. Grant that $Lx\ne0$ without granting its sign. Let $r=k+1$ be the **least** stop in Lemma 5.1.

**Lemma 5.4 (Free comparisons and the last sign).** The values of $L,g_1,\ldots,g_k$ can be assigned arbitrarily. There is a fixed $\lambda\ne0$ in $K$ such that $S_r(Bx)$ is the first nonzero entry of

$$
 g_1x,\ldots,g_kx,\ \lambda Lx
$$

on live inputs.

**Proof.** At each $j<r$ there is a vector annihilated by all earlier rows on which $g_j$ is nonzero. Adding a suitable multiple sets the next value without disturbing the others. Choose $p$ with $Lp=1$ and $g_1p=\cdots=g_kp=0$. Put $\lambda=g_rp$. If $\lambda=0$, then $Bp\in Q_r$, which would imply $p\in Q_r$ by invariance and invertibility, a contradiction. On the branch where all $k$ earlier entries vanish, $x-(Lx)p$ belongs to $Q_r$. The stopping condition gives $g_rx=\lambda Lx$ there. On other branches the last entry is immaterial. $\square$

**Theorem 5.5 (Least linear information).** Let $A:X\to W$ be any linear observation with unrestricted subsequent processing. It decides return on the whole live domain exactly when every row in the following list vanishes on $\ker A$.

| Least stop | Required rows | Minimum rank |
|---|---|---:|
| $r=1$ | none | $0$ |
| $r=2$ | $g_1+\lambda L$ | $1$ |
| $r\ge3$ | $L,g_1,\ldots,g_k$ | $r$ |

For a list of scalar readings, the condition says that each required row belongs to their span. Indeed a row $h$ vanishing on $\ker A$ defines a linear functional on $\operatorname{im} A$ by $Ax\mapsto h(x)$. Extending that functional to the observation space expresses $h$ as a combination of the readings. Conversely any combination vanishes on their common kernel.

**Proof. One row in the scan.** Return means that the first nonzero entry equals $-Lx$. For $k=0$ this says $\lambda=-1$, a constant test.

**Two rows.** For $k=1$ put $h=g_1+\lambda L$. Checking the three possible values of $g_1x/Lx$ gives return exactly when $hx=0$ for $\lambda=1$, and when $hx\ne0$ for $\lambda=-1$. If $Az=0$ but $hz\ne0$, choose $hx=0$ with $Lx$ nonzero and different from $-Lz$. Lemma 5.4 permits this choice. The two live inputs $x,x+z$ now disagree.

**Three or more rows.** Suppose $k\ge2$ and $Az=0$. We must have $Lz=0$. Otherwise rescale $z$ to have $Lz=1$. Set $Lx=1$, so $L(x+z)=-1$. Write $a=g_1z$. If $a=0$ set $g_1x=1$. Otherwise set $g_1x=0$ and $g_2x=a$. The two states have the same first nonzero earlier sign but opposite current signs. Their answers differ.

To see why each earlier row is also needed, set $Lx=1$ and $g_ix=g_iz$ for every free entry. Any first nonzero entry doubles under translation by $z$ and thus reverses its sign. So every $g_iz$ must vanish. Conversely the listed data fix the test in every case.

<!-- keep 6 lines -->

**Attaining the bounds.** Observing the required rows themselves attains each bound. For $k=0$ the answer is constant. For $k=1$ the required row is nonzero by Lemma 5.4. For $k\ge2$ that lemma gives $k+1=r$ independent rows. Since each must factor through $A$, their joint rank is a lower bound on the rank of $A$. $\square$

Under the switching criterion the reference scan gives the same answer on the whole domain, so these bounds apply there too. The reader is promised liveness, with the sign of $Lx$ hidden. One linear observation must work across all live inputs. The rank counts independent scalar readings of the present. The answer itself is a single bit.

**Three costs in the same space.** Keep $x=(a,b,c)$ and $Lx=a$ in dimension three. Shift the first one, two or three coordinates cyclically, reversing the sign of the one that wraps round. Each row below is a separate single-route system. The listed held form verifies (1).

| Predecessor $Bx$ | Held form $e(x)$ | Scan before $x$ | Least stop | Minimum rank |
|---|---|---|:---:|:---:|
| $(-a,b,c)$ | $-a$ | $-a$ | $1$ | $0$ |
| $(b,-a,c)$ | $-a-b$ | $b,-a$ | $2$ | $1$ |
| $(b,c,-a)$ | $-a-b-c$ | $b,c,-a$ | $3$ | $3$ |

In the first row every live change is a return. In the second, $b=0$ sends us to $-a$, and $b=-a$ already gives a return. Only $b=a$ fails. Measuring $b-a$ therefore suffices. In the third row, when $b=0$, the inputs $(1,0,1)$ and $(1,0,-1)$ agree on that measurement and give opposite answers. Theorem 5.5 goes further. **Every** rank-two observation identifies some pair of live states with opposite answers. This is the first instance of the jump to the full rank $r$ of the scan.

## 6. When reliability forces an exchange

In the middle row above, one difference settles the return question. Could a network make a difference of that kind available to a reader? Suppose we compare the receiver with a third participant. We can test their equality now. We want to know what the intervening contacts must have done for this equality to answer the return question on **every** admissible history.

Call the receiver $\mathsf e$, its sole partner $\mathsf a$ and the third role $\mathsf b$. Upright letters name roles. The forms they hold are $u,v,w$, respectively. A **slice** is the configuration immediately after the receiver replies to its partner. A configuration is $(u,z)\in K\times Z$, where $u$ belongs to the receiver and $z$ describes the exterior. The partner holds $v(z)$ and a third role holds $w(z)$. During the interval the receiver is isolated until delivery. Route $i$ supplies exterior outputs $r_i(z),s_i(z)$, independent of $u$. Allow a fresh choice from a nonempty route family at each visit. Assume each complete step $(u,z)\mapsto(u',z')$ is a bijection on the full product with

$$
 u'=m(r_i(z),u),\qquad v(z')=u,\qquad w(z')=s_i(z). \tag{5}
$$

The middle equality expresses the reciprocal reply. After $r$ acts on $u$, the new $m(r,u)$ acts on $r$, giving $u$. Thus the present increment $L(u,z)=u-v(z)$ satisfies (1). There is no assumption that $w$ holds a past form.

<!-- keep 12 lines -->

**Theorem 6.1 (Necessary and sufficient exchange).** Let $+$ be any binary operation on $Z$. Require $f(z+y)=f(z)+f(y)$ in $K$ for $f=v,w$ and each $r_i$. Suppose $v(z_0)\ne w(z_0)$ somewhere. Under (5), agreement $u=w(z)$ correctly answers every live return question with a preceding change if and only if

$$
 r_i(z)=w(z),\qquad s_i(z)=v(z)\qquad\text{for every }i,z. \tag{6}
$$

The operation on $Z$ needs no associativity, identity, inverses or commutativity. Neither additivity of $s_i$ nor finiteness of $Z$ is required.

**Proof. Necessity.** We first force the output $s$ by looking at two consecutive changes. A silence between changes will then constrain $r$.

**Step 1. Two changes force a copy.** Fix a route and exterior assignment and suppress the indices. First choose any $u$ distinct from both $v$ and $r$. The change from $v$ to $u$ is followed by a change to $m(r,u)$. Correctness at the new slice demands

$$
 [m(r,u)=s]\ \longleftrightarrow\ [m(r,u)=v].
$$

If $r\ne v$, the remaining choice of $u$ gives $m(r,u)=v$, forcing $s=v$. If $r=v$, the two choices of $u$ give both other forms. Neither can equal $s$. Again $s=v$. This proves the copy for every assignment and route.

**Step 2. One silence rules out three different forms.** Choose $u=v$ with $w\ne v$ and $r\ne v$. The current visit was silent. By the copy just proved, the preceding slice had receiver $v$ and partner $w$. Hence the earlier actual change was from $w$ to $v$. Reliability at the next change requires $m(r,v)=v$ exactly when $m(r,v)=w$. The first equality is false. This excludes the case of three distinct $v,w,r$. Consequently

$$
 (v-w)(z)=0\quad\text{or}\quad(r-v)(z)=0\quad\text{or}\quad(r-w)(z)=0.
$$

**Step 3. Additivity forces the exchange.** The first difference is nonzero somewhere by hypothesis. For the second, take the inverse image of $(v(z_0),z_0)$. Its receiver equals $v(z_0)$ by the reply law, so delivery there was silent and $r=v(z_0)$. Its $s=w(z_0)$ differs from $r$, and $s=v$ by the copy. Thus $r-v$ is nonzero somewhere.

Write the three differences in order as $f,g,h$. Choose $y$ with $f(y)$ and $g(y)$ both nonzero. If separate witnesses each make the other difference zero, their sum works. Then $h(y)=0$. Examine

$$
 z,\qquad z+y,\qquad (z+y)+y.
$$

Along this list $f$ takes the three different values $f(z)+j f(y)$ for $j=0,1,2$. So $f$ vanishes once and $g$ vanishes once. At some position both are nonzero, forcing $h$ to vanish there. Yet $h$ is constant along the list because $h(y)=0$. Thus $h(z)=0$ for every $z$. The parentheses are the only grouping we used. This proves (6).

<!-- keep 11 lines -->

**Sufficiency.** Under (6) the three forms update by

$$
 T(u,v,w)=(-u-w,u,v). \tag{7}
$$

Look back one slice from a live visit. If the previous slice was live, its partner held the form before that change. Equation (7) has copied it into the current third coordinate. Thus $u=w$ tests precisely for return.

If the previous slice was silent, write its triple as $(p,p,q)$. The current triple is $(-p-q,p,p)$. Liveness forces $q\ne p$, so the current receiver differs from both $p$ and $q$. One step further back the first two forms were $p,q$ by (7). That visit was live, and its earlier form was $q$. Both the comparison and the return test are therefore false. These cases exhaust the possibilities. $\square$

Only Step 3 uses addition on the exterior. The next example keeps the copy and changes the delivery on a single row of a table. It shows why that step matters.

**Example 6.2 (Reliable comparison without additivity).** Keep the same comparison $u=w$ and let $Z=K^2$ with coordinates $v,w$. For a single route put

$$
 s=v,\qquad r(v,w)=
 \begin{cases}1-w,&v=0,\\w,&v\ne0.\end{cases}
$$

The update $(u,v,w)\mapsto(-u-r,u,v)$ is reversible and the comparison is reliable, although (6) fails.

**Proof. Reversibility.** From an output $(p,q,t)$ recover $u=q$, $v=t$ and $r=-p-q$. The missing $w$ is $1-r$ if $t=0$ and $r$ otherwise. In particular $r(0,0)=1$, which rules out both additivity and $r=w$.

**Reliability.** In the second case below the last two forms agree but the receiver differs from them. Define

$$
 d(u,v,w)=\begin{cases}
 v-w,&v\ne w,\\
 u-v,&v=w\ \text{and}\ u\ne v,\\
 2,&u=v=w=0,\\
 0,&u=v=w\ne0 .
 \end{cases}
$$

Write $x'$ for the updated triple. If $u\ne v$, then $v'=u\ne v=w'$, so $d(x')=u-v=L(x)$. If $u=v\ne0$, then $v'=w'=v$ and $u'-v'=v-w$. Hence $d(x')=v-w=d(x)$, including when $v=w$. Finally, for $u=v=0$ and $w=0,1,2$ in turn, both $d(x')$ and $d(x)$ take the values $2,2,1$. This proves (3).

On a live triple with $v\ne w$, $d+L=u-w$. If $v=w$, then $d+L=2(u-v)\ne0$ and $u\ne w$. Theorem 4.2 now gives the prescribed comparison on all witnessed live histories. $\square$

The exchange and the example give the same comparison from different mechanisms. If we did not know which comparison to try, could we discover the relevant participants by watching later responses?

<!-- keep 12 lines -->

### 6.1. The least group of roles

Work on a finite product of ternary coordinates. A contact applies $m$ to source and target, replacing only the target. The receiver $\mathsf e$ and partner $\mathsf a$ hold $(u,v)$ just after the reply. Each route consists of contacts avoiding $\mathsf e$, followed by delivery and reply. All assignments and all route words are admitted. Write $F_i$ for route $i$. Contacts are linear, invertible and preserve constant assignments.

Fix a live pair. For each common finite word of routes compare the successive receiver increments, either with zero entries retained or with them erased. Starting from $u$, addition reconstructs the corresponding forms. The pair is included in the data. A single common renaming can align it to $(0,1)$ because all permutations of three forms are affine and the contacts commute with them.

**Theorem 6.3 (Least sufficient roles).** Put $L=\mathsf e^*-\mathsf a^*$, the difference of the two coordinate projections, and let $V$ be the span of all $L F_{i_j}\cdots F_{i_1}$, including $L$ itself. The union of the coordinate supports of these rows is the unique least set containing $\mathsf e,\mathsf a$ that determines every such receiver record. Erasing silent visits leaves this minimum unchanged.

**Proof.** Each row evaluates the increment at one visit. Agreement on its support fixes its value. A coordinate absent from every generating row is absent from the span.

Conversely suppose an omitted coordinate occurs with nonzero coefficient. Take a word reaching such a row and its first visit with this property. Vary just this coordinate through $t\in K$, keeping the pair live. All earlier increments and silences agree. At this visit the increment is $A+Bt$ with $B\ne0$. Two choices give $1$ and $-1$. Both visits survive erasure and the first differing emitted forms are distinct. No subsequent delivery can remove this discrepancy. $\square$

Thus a calculation with linear rows settles a question about a record with variable length. Its necessity uses the freedom to vary an omitted coordinate independently. On a restricted support that freedom can fail.

### 6.2. What a sufficient triple forces

Suppose $\mathsf e,\mathsf a,\mathsf b$ suffice and the record varies at fixed live $u,v$. Write $w$ for the form at $\mathsf b$. Let $r,s$ be the outputs at $\mathsf a,\mathsf b$ of the exterior part of a route, just before the next delivery. The next triple is $(-u-r,u,s)$. If the next exterior response after that is $r'$, the first two increment rows evaluate to $u-r$ and $(-u-r)-r'$. These are the two rows needed below.

**Theorem 6.4 (Six autonomous triple laws).** For each route $r,s$ are distinct members of the list $v,w,z=-v-w$. Conversely any choice of these ordered pairs acts autonomously on the triple. Variation requires some $r\ne v$ as a function, which also suffices.

**Proof.** By Theorem 6.3 the attempted increment rows have support within the triple on the full product. Thus $u-r$ removes the hidden coordinates from $r$. The exterior cannot use $u$. Linearity and preservation of constants leave $r=Av+Bw$ with $A+B=1$, giving the three possibilities. If every $r=v$, the pair closes by itself. Otherwise a route with $B\ne0$ gives variation at the first delivery.

Append a route with $B\ne0$ to any first route. Its exterior response now reads $Au+Bs$. The second increment and the intervening receiver form are fixed by the initial triple. Hence so is $s$. As for $r$, the exterior cannot use $u$, and linearity and preservation of constants give the same three possibilities. Surjectivity onto the full product allows an output with $0$ at $\mathsf a$ and $1$ at $\mathsf b$, so $r,s$ cannot be identical functions. The converse follows by iteration. $\square$

Name a law by its two outputs in order. Thus $\mathtt{wv}$ means $r=w,s=v$, the exchange, while $\mathtt{zw}$ means $r=-v-w,s=w$. For a **fixed** law $\ell$, denote the map to the next actual change by $E_\ell$. Starting live, apply the triple update once, then once more if the first visit was silent. Substitution in the six laws shows that a second silence is impossible. How much of the law can a receiver recognise if it records only changes?

<!-- keep 15 lines -->

**Proposition 6.5 (What the receiver record misses).** The invertible change $J(u,v,w)=(u,v,w+v-u)$ satisfies

$$
 J E_{\mathtt{wv}}=E_{\mathtt{zw}}J,\qquad E_{\mathtt{wz}}=E_{\mathtt{zv}}
$$

on live triples. From corresponding live starts $x,Jx$, the repeated laws $\mathtt{wv}$ and $\mathtt{zw}$ give the same sequence of receiver forms **at actual changes**, with silent attempts omitted. For $\mathtt{wz},\mathtt{zv}$ repeated separately, the current return test in both cases is $w=u$ or $w=v$. Switching at a silent visit can invalidate that test.

**Proof. Repeating one law.** Subtract $v-u$ to invert $J$. Substitute the three representatives $(0,1,w)$, skipping a silence if necessary. For $\mathtt{wv}$ their next live triples in order $w=0,1,2$ are $(2,0,0)$, $(2,0,1)$ and $(1,0,1)$. Applying $J$ gives the $\mathtt{zw}$ outputs from the transformed inputs. Direct substitution gives the second identity as well. Common affine renaming covers every live triple. The first two coordinates are fixed by $J$, so induction gives the record identity. For either of $\mathtt{wz},\mathtt{zv}$, the displayed return test at the next change is exactly the equality of its receiver with the earlier $v$. The live visit map is a permutation, giving the test everywhere.

**Switching at a silence.** Now start from $(1,2,1)$ using $\mathtt{wz}$, or from $(1,0,2)$ using $\mathtt{zv}$. Both reach the silent triple $(1,1,0)$. Apply $\mathtt{zv}$ in both cases to reach $(0,1,1)$. The form to compare with $0$ was respectively $2$ or $0$. Even identical continuations cannot settle which history occurred. $\square$

Keeping silent attempts changes what the reader can distinguish. Here is the first step from two corresponding live starts.

| Fixed law | Start | After one attempt | At the first change |
|---|---|---|---|
| $\mathtt{wv}$ | $(0,1,0)$ | $(0,0,1)$ | $(2,0,0)$ |
| $\mathtt{zw}$ | $(0,1,1)$ | $(2,0,1)$ | $(2,0,1)$ |

The first attempt leaves the two receivers at $0$ and $2$. Their first changed form is $2$ in both cases. The conjugacy compares the columns of actual changes only.

**Corollary 6.6 (Two additional participation tests).** Among the six repeated laws, $\mathtt{wv}$ alone changes some pairwise equality at every successive actual change and also changes the endpoint form of $\mathsf b$ on at least one such interval.

**Proof.** On live triples the equalities are specified by $w=v$ and $w=u$. Evaluating the three representatives shows that precisely $\mathtt{vw},\mathtt{wv},\mathtt{zw}$ change the pattern on every interval. Precisely $\mathtt{vz},\mathtt{wv},\mathtt{wz},\mathtt{zv}$ allow the third form to change between endpoints. Intersect the lists. $\square$

These extra requirements involve observations beyond the receiver forms at actual changes. In particular $\mathtt{zw}$ freezes $\mathsf b$ at the endpoints, while the conjugacy in Proposition 6.5 hides that difference from the receiver.

<!-- keep 11 lines -->

### 6.3. What the next silence tells us

Return to the exchange $\mathtt{wv}$. The same comparison that settles the past also predicts silence at the next attempt.

**Corollary 6.7 (Renewal of the comparison).** Under the exchange (6) the triple update is reversible. The next delivery is silent exactly when $u=w$. Its increment is $(u-v)+(v-w)$.

**Proof.** The inverse sends $(p,q,r)$ to $(q,r,-q-p)$. Substitute (7) and use $-2u=u$ in $K$. $\square$

A live return therefore predicts a silent delivery. To report that silence a participant would need a way to register visits even when its form does not change.

Can individual contacts produce the exchange? We now specify who meets whom and in what order.

## 7. Order selection without a return label

Place five roles on the network in Figure 7.1. A contact $\mathsf i\to\mathsf j$ leaves the source unchanged and replaces only the target by $x_{\mathsf j}\gets-x_{\mathsf i}-x_{\mathsf j}$. Every assignment to the five roles is possible. For the rest of the volume the coordinates, in order, are

$$
 \begin{array}{c|ccccc}
 \text{role}&\mathsf e&\mathsf a&\mathsf b&\mathsf c&\mathsf d\\
 \text{digit}&0&1&2&3&4\\
 \text{form}&u&v&w&y&t
 \end{array}
$$

![Nine directed links on five roles. The receiver e exchanges contacts only with a. The two departures from a to b are the only repetition in a shortest closed walk using every link.](figures/contacts.png)

*Figure 7.1. The small numbers are the digits in a word. A shortest closed walk covering all nine links follows the heavy arrow twice and every other arrow once.*

**Reading a word.** The digits list the successive sources around a closed walk. Each acts on the next, and the last acts on the first. In order 4, `0123421241` begins with the reply $\mathsf e\to\mathsf a$. Our starting slice is just **after** that reply. Begin instead at the first `1`, follow the walk back to `0` and finish with the reply. Reversing this list undoes the step because each contact is its own inverse.

<!-- keep 17 lines -->

**One complete lap of order 4.** Only the target changes in each row. The middle two columns give the values **just before** the contact. For example, in row 2 the source already holds $-v-w$ from row 1.

| Step | Contact | Source | Old target | New target |
|---:|:---:|---|---|---|
| 1 | $\mathsf a\to\mathsf b$ | $v$ | $w$ | $-v-w$ |
| 2 | $\mathsf b\to\mathsf c$ | $-v-w$ | $y$ | $v+w-y$ |
| 3 | $\mathsf c\to\mathsf d$ | $v+w-y$ | $t$ | $-v-w+y-t$ |
| 4 | $\mathsf d\to\mathsf b$ | $-v-w+y-t$ | $-v-w$ | $-v-w-y+t$ |
| 5 | $\mathsf b\to\mathsf a$ | $-v-w-y+t$ | $v$ | $w+y-t$ |
| 6 | $\mathsf a\to\mathsf b$ | $w+y-t$ | $-v-w-y+t$ | $v$ |
| 7 | $\mathsf b\to\mathsf d$ | $v$ | $-v-w+y-t$ | $w-y+t$ |
| 8 | $\mathsf d\to\mathsf a$ | $w-y+t$ | $w+y-t$ | $w$ |
| 9 | $\mathsf a\to\mathsf e$ | $w$ | $u$ | $-u-w$ |
| 10 | $\mathsf e\to\mathsf a$ | $-u-w$ | $w$ | $u$ |

Watch rows 6 and 8. In row 6 the terms involving $w,y,t$ cancel, leaving $v$ at $\mathsf b$. In row 8 the two appearances of $y-t$ have opposite signs. The new value at $\mathsf a$ is $-2w=w$. The exterior has exchanged $v$ and $w$ **before** the receiver is touched. Delivery and reply complete the map

$$
 (u,v,w,y,t)\longmapsto(-u-w,u,v,v+w-y,w-y+t).
$$

**The eight orders.** Keep the same counts on the arrows. Here are the eight orders, starting at $\mathsf e$. Section 7.1 explains why this list is exhaustive.

| Order | Printed word | Order | Printed word |
|---|---|---|---|
| 1 | `0121234241` | 5 | `0123424121` |
| 2 | `0121242341` | 6 | `0124123421` |
| 3 | `0123412421` | 7 | `0124212341` |
| 4 | `0123421241` | 8 | `0124234121` |

**Proposition 7.1 (Two reductions).** Each order uses $\mathsf a\to\mathsf b$ twice and every other link in Figure 7.1 once. Order 3 sends $(u,v)$ to $(-u-v,u)$ independently of the other forms. Order 4 sends $(u,v,w)$ to $T(u,v,w)$ independently of $y,t$. For order 4 the comparison $u=w$ is reliable.

**Proof.** Count adjacent pairs including closure. For order 3 the first four targets $\mathsf{b,c,d,a}$ receive $-v-w,v+w-y,-v-w+y-t,w-y+t$. The next three targets $\mathsf{b,d,b}$ receive $v+y-t,w+y-t,-v-w+y-t$ respectively. The last exterior contact sends $v$ to $\mathsf a$, so delivery and reply give the asserted pair. For order 4 the trace above gives (5) and (6). The sufficiency direction of Theorem 6.1 gives reliability. $\square$

Now allow any subset $M$ of the eight orders. Each trial uses a finite sequence of members of $M$. Compare two initial states at a live visit, matched in $u,v$, and use the **same** sequence in both trials. Count attempted deliveries, including silent ones.

- **Variation** means that for some such trial the final receiver forms differ.
- **Sufficiency of $k$** means that also matching the initial form of role $k\in\{\mathsf b,\mathsf c,\mathsf d\}$ guarantees identical final receiver forms in every trial.

<!-- keep 17 lines -->

**Theorem 7.2 (Selection within the catalogue).** Variation and sufficiency of $k$ hold together exactly for $M=\{4\}$ and $k=\mathsf b$.

**Proof. Eliminating orders.** Start at $x_*=(0,1,0,0,0)$. In each column keep the indicated role fixed. The cell names a different role whose form can be changed from zero to one to separate the final receiver forms after one or two repetitions of that order. A dash marks a case still to examine.

<!-- keep 7 lines -->

| Order | Match $\mathsf b$ | Match $\mathsf c$ | Match $\mathsf d$ |
|---|---|---|---|
| 1, 2, 5, 6, 8 | $\mathsf d$ | $\mathsf d$ | $\mathsf c$ |
| 3 | **—** | **—** | **—** |
| 4 | **—** | $\mathsf b$ | $\mathsf b$ |
| 7 | $\mathsf c$ | $\mathsf b$ | $\mathsf c$ |

<!-- keep 6 lines -->

For instance, matching $\mathsf b$ in order 7 leaves $\mathsf c$ free. Changing $y$ from zero to one distinguishes the two trials. The other entries follow by the same substitution.

**The remaining cases.** Thus only 3 and, when $k=\mathsf b$, 4 can remain. Order 3 alone preserves equality of the first two forms under every repetition, precluding variation. If both orders are allowed, apply 3 then 4 to $x_*$ and $(0,1,0,0,1)$. Their receiver forms differ despite the initial match in $\mathsf b$. Finally, 4 alone preserves equality of the whole triple by induction, and changing only $w$ at $x_*$ changes the next receiver form. $\square$

No return answer entered this selection test. The catalogue, the matched coordinates and the two requirements all did. An actual mechanism selecting encounters would have to account for those restrictions.

### 7.1. Which circulation was supplied?

Why double the arrow from $\mathsf a$ to $\mathsf b$? In a closed walk the number of arrivals must equal the number of departures at every role. A set of link counts satisfying these balance equations is called a **circulation**.

**Proposition 7.3 (Least counts and larger alternatives).** The counts in Proposition 7.1 are the componentwise least positive integer circulation on these nine directed links. With the support and the single visit to $\mathsf e$ fixed but the other counts allowed to vary, all six triple laws occur. Even identical larger counts can permit both $\mathtt{wv}$ and $\mathtt{zw}$.

**Proof. Least counts.** Write $n_{ij}$ for the number of contacts from role $\mathsf i$ to role $\mathsf j$. Balance at $\mathsf e$ gives $n_{\mathsf{ea}}=n_{\mathsf{ae}}$. At $\mathsf a$ these cancel, leaving

$$
 n_{\mathsf{ab}}=n_{\mathsf{ba}}+n_{\mathsf{da}}\ge 2.
$$

Order 4 attains all the lower bounds together. For these counts the first two departures from $\mathsf a$ must go to $\mathsf b$ before closure at $\mathsf e$. There are six possible lists of departures at $\mathsf b$ and two at $\mathsf d$. Starting at $\mathsf e$, follow the next unused departure at each visit. Discarding walks that close before all links are exhausted leaves exactly the eight printed orders.

<!-- keep 10 lines -->

**Larger counts.** Substituting the following words gives all six laws. The two words in the last column have matching counts. A dash means that no second word is needed for that row.

| Exterior outputs | Witness | Matched larger counts |
|---|---|---|
| $\mathtt{vw}$ | `01212341212412421` | **—** |
| $\mathtt{vz}$ | `012342124121` | **—** |
| $\mathtt{wv}$ | `0123421241` | `01212342124121` |
| $\mathtt{wz}$ | `01234212424241241` | **—** |
| $\mathtt{zv}$ | `012341212412421` | **—** |
| $\mathtt{zw}$ | `012123421241` | `01234212412121` |

In the last column $\mathsf a\to\mathsf b$ occurs four times, $\mathsf b\to\mathsf a$ three times and each other link once. Apply Proposition 6.5 to the resulting triple laws. $\square$

This last equality compares records of actual changes from corresponding hidden states. Theorem 7.2 compares attempted visits from matched coordinates. Neither comparison selects a circulation by itself.

### 7.2. Renewal on a restricted set

The trace of order 4 shows that the first three outputs are independent of $y,t$. Could the other two roles nevertheless record the comparison at each lap? Try reading differences from the fifth role. We shall find exactly which initial states allow this record to renew itself.

**Proposition 7.4 (A participant can reset).** For order 4 put $X=y-t$, $Y=v-t$ on the post-reply slice. The update $(X,Y)\mapsto(Y,X+Y)$ holds for two consecutive laps exactly when

$$
 y=w,\qquad t=v+w-u.
$$

This set is invariant in both directions. On it $t'=t$ at each lap boundary. Excluding the constants, $X\ne0$ detects a live delivery and $Y=0$ detects a live return.

**Proof.** Use the ten-step trace in §7. Put $h=y-w$, $Q=u-v+w+y+t$ and $r=u-w$. Then

$$
 h'=-h,\quad Q'=Q,\quad t'=t-h,\quad
 X'=Y,\quad Y'=X+r,\quad Y=r+h-Q .
$$

The proposed update requires $h=Q$ now and $-h=Q$ next. This is equivalent to $h=Q=0$, precisely the two stated restrictions. They give $X=u-v$ and $Y=u-w$. Simultaneous vanishing forces a constant assignment. Apply Proposition 7.1 for return. $\square$

Here reset means restoration of the value at the start of the lap. Different starting triples can restore different values. The result supplies neither a unique blank value nor convergence from other initial assignments. The constraints fix $y,t$ for each triple. Of the $27$ assignments, $3$ are constant, $6$ are silent and non-constant ($u=v\ne w$), and $18$ are live. Of these $18$, $6$ are returns ($u=w\ne v$). Since $X'=Y$, the equality $y'=t'$ carries the earlier answer after the lap. The construction does not explain why the initial assignments would be restricted this way.

## 8. What one step can hide

Return to the live configuration $x_*=(0,1,0,0,0)$ of §7. The reader knows all five forms. Can the reader say whether the last change was a return? Can the reader say what the next attempt will deliver? Use the same network and the same digit key as in Figure 7.1. This time the walks are longer. To read the table, begin with A and C. They give the same next colour $0$, even though their last two coordinates differ.

| Route | Printed word | Next assignment from $x_*$ |
|---|---|---|
| A | `01212342412421` | $(0,0,1,2,2)$ |
| B | `01234121242421` | $(0,0,1,1,0)$ |
| C | `01212423412421` | $(0,0,1,0,1)$ |
| D | `01212123424241` | $(2,0,0,0,0)$ |
| F | `01242341212421` | $(2,0,2,0,1)$ |
| G | `01242123424121` | $(1,0,1,2,1)$ |

**Proposition 8.1 (Identical directed counts).** Each route uses $\mathsf{ab}$ three times, $\mathsf{ba},\mathsf{bd},\mathsf{db}$ twice each, and $\mathsf{ea},\mathsf{ae},\mathsf{bc},\mathsf{cd},\mathsf{da}$ once each, writing $\mathsf{ij}$ for $\mathsf i\to\mathsf j$. Each is reversible and satisfies (1) with $e(x)=u$ and $L(x)=u-v$. The table gives the resulting full assignments. For every input, A and B induce the same triple update $T$. Route C gives $(-u-w,u,v+y-t)$ on the triple.

**Proof.** Read the directed edges as in §7. Inverting the last two contacts gives the former receiver form $v$, regardless of the exterior. Counting and substitution give the table and the three coordinate identities. $\square$

Now give the reader a pair of permitted routes, say A and C. At every visit either member can be used, with no report of the choice. The pair stays fixed throughout a case. We change the pair between cases.

Recall at $x_*$ asks whether all finite witnesses give the same current return bit. One-step prediction asks whether both routes give the same **held form after the next attempt**, even if that attempt is silent. Both questions concern agreement over possibilities. No probability distribution on the routes is assumed.

**Theorem 8.2 (Four outcomes at one present).** With the complete present fixed at $x_*$ and the directed counts fixed as above, the following four possibilities occur.

| Permitted pair | Current return determined | Next attempt determined | Possible forms |
|---|---|---|---|
| A, B | Yes, return | Yes | $0$ |
| F, G | Yes, return | No | $2$, $1$ |
| A, C | No | Yes | $0$ |
| G, D | No | No | $1$, $2$ |

![A/B settles both questions. F/G settles only the past, A/C only the next form and G/D neither.](figures/four-answers.png)

*Figure 8.1. Each cell specifies a known pair of routes. Either route may be taken at every visit without reporting the choice. The present and directed counts stay fixed. Moving right loses agreement after one attempt. Moving down loses recall.*

For A and B the entire receiver sequence is independent of switching from every initial state. For A and C the two possible next receiver forms agree whenever both routes start at the same state. For F and G the next changes at $x_*$ are respectively a nonreturn and a return.

**Proof. Positive recall.** The claims for A/B and F/G hold on the whole space. For A and B take $d_{AB}=v-w$ when $v\ne w$ and $d_{AB}=u-v$ otherwise. For F and G let $d_{FG}$ be the first nonzero entry, or zero if all vanish, in

$$
 v-t,\quad -u-v+w+t,\quad -u+v-y+t,\quad -u+v+w+y+t.
$$

For each word reverse its contacts to obtain the predecessor $x^-$. Compare the proposed value at $x$ with $L(x^-)$ if $x^-$ is live and with the value at $x^-$ otherwise. The $243$ assignments for each of four routes give $972$ checks of (3). Theorem 4.2 extends the result to every history. At $x_*$ both certificates give $1$ and $L(x_*)=2$. In each pair a live predecessor witnesses $1$.

**Two ambiguous pasts.** For A and C, one inverse A step witnesses $1$. One inverse C step is silent and a second witnesses $2$. Read forwards, the two possible endings in receiver forms are $0,1,0$ and $2,1,1,0$. These are exactly the two histories of Figure 1.1 with one extra blue visit in the lower row. For G and D the respective single inverse steps witness $1$ and $2$. Only $1$ cancels $2$. Both ambiguities occur with identical entire presents, so no further observation of that present resolves them.

**The next attempt.** Read the next forms from Proposition 8.1. For A and B induction gives $T^n$ on the triple for every word of length $n$, although the exterior outcomes differ already at $x_*$. For A and C compare the first coordinate. Finally F and G give increments $2$ and $1$ after the current $2$. Only G cancels it. $\square$

The four cells describe logical independence for **one attempt**. Two further questions change the picture. How much of the present must the reader see? How far into the future must agreement persist?

### 8.1. The cost of the same answer

**Proposition 8.3 (Two costs of reading a return).** Give the reader only the promise $L=u-v\ne0$, with its sign hidden. For each indicated pair a single linear observation, followed by arbitrary processing, must decide return on the whole live domain. The minimum ranks are as follows.

| Pair | Least stop | Sufficient rows | Minimum rank |
|---|:---:|---|---:|
| A, B | $2$ | $u-w$ | $1$ |
| F, G | $4$ | $L,g_1,g_2,g_3$ | $4$ |

**Proof.** For A and B the first earlier row is $g_1=v-w$. The next is $L-g_1$ for either predecessor. The first two rows $L,g_1$ are independent, and the coefficient of $L$ at the stop is $1$. Theorem 5.5 gives the single row $g_1+L=u-w$. Its zero test answers the question.

For F and G use F as reference. Reverse the contacts of F successively to obtain

$$
 \begin{aligned}
 g_1&=v-t, & g_2&=-u-v+w+t,\\
 g_3&=-u+v-y+t, & g_4&=-L-g_1+g_2-g_3 .
 \end{aligned}
$$

The common kernel of $L,g_1,g_2,g_3$ consists precisely of the constant assignments. Indeed $L=g_1=0$ gives $u=v=t$. Then $g_2=0$ gives $w=u$ and $g_3=0$ gives $y=u$. The kernel has dimension one, so these four rows are independent. The expression for $g_4$ gives the first stop.

It remains to check switching. Substituting the two inverse contact words gives

$$
 (L,g_1,g_2,g_3)(B_G x)-(L,g_1,g_2,g_3)(B_F x)
       =(0,0,g_2(x),g_2(x)).
$$

By the time either of the last two comparisons is needed in (4), the preceding test has already required $g_2(x)=0$. Thus (4) passes and Theorem 5.5 gives rank four. $\square$

At $x_*$ the first backward increments for F and G are both $1$. The search stops at once. Yet $g_2(B_F x_*)=1$ and $g_2(B_G x_*)=0$. Demanding equality of later rows everywhere would reject a valid reader. The order of the tests is essential.

<!-- keep 33 lines -->

### 8.2. Agreement at every horizon

A and C give the same next form from every common start. Why does this fail to settle the past at $x_*$? All four two-letter words give $2$ there, yet the hidden states can differ. AAA and CCA reveal the difference on the third attempt.

![From the common start, AAA gives held forms 0, 0, 2, 1 and CCA gives 0, 0, 2, 2.](figures/horizons.png)

*Figure 8.2. The first attempt is silent along both paths. The second changes both forms to 2. On the third attempt both paths use A, yet only the upper receiver changes.*

For A and B the triple follows $T^n$ for every word of length $n$. Theorem 2.7 explains why a pair with ambiguous recall, such as A and C, must eventually give different predictions.

<!-- keep 18 lines -->

**Corollary 8.4 (Prediction of every held form forces recall).** Suppose a nonempty family of permutations $F_i$ on a finite set has predecessors $B_i=F_i^{-1}$ satisfying (1). Allow every finite word and hide all route choices. If at a live $x$ the held form $e(F_u x)$ depends only on the length of $u$, there is exactly one $v$ with $H(x,v)$.

More generally, suppose an initial observation $O$ and the attempted length together determine the held form at every horizon, including zero. Then a single decoder of $O$ answers the current return question throughout the live domain.

**Proof.** Give every letter the same label in Theorem 2.7 and take $q=e$. Compare the chosen launch with itself, or any two launches with the same observation. At each backward depth all compatible words give the same form.

Start at depth one, just before the current visit. Compare depths one and two, then two and three, and so on. At the first unequal pair the deeper form is the one held before the preceding change. Such a pair exists at a live start. Repeating any one predecessor eventually returns to the start on its finite cycle, where the current change is encountered again. All finite witnesses therefore give the same earlier form.

Depth zero gives a common present form. Comparing it with the earlier form defines the answer on each fibre meeting the live domain. Extend the decoder arbitrarily elsewhere. $\square$

The proof needs the full held form after every attempt, including silences, under every switch. Binary tests, erased repetitions and separate trials of fixed routes change the question. Partial route labels still require matching backward reports in Theorem 2.7.

## 9. What has been determined

The reader who saw only blue followed by red had an obvious reason to hesitate. A colour was missing. By §8 the reader knows **every** present colour, every directed contact count and the two routes on offer. For A and C the same hesitation is still justified. Both histories from the opening page lead to this complete present, and both routes even predict the next red.

Now replace C by B. The reader has gained no extra measurement. The two routes still leave different exterior states, but the first three forms now follow the same law. The third form settles the return question, and the receiver’s colour is fixed at every future attempt. We can explain why the prediction succeeds without deciding which route occurred.

A and B illustrate Corollary 8.4. If the routes are permutations of a finite set and may switch freely, agreement about every future held form settles the preceding change at a live present. F and G show why the converse fails. The reader can certify a return now, yet either of two colours can arrive next.

Three questions about the reader have different answers. How many linear readings of the present suffice for recall? Theorem 5.5 gives their least rank. Which participants must supply their forms to predict a sequence of responses along a specified route word? Theorem 6.3 finds the least set of roles. Can a particular participant obtain the relevant data? Proposition 2.8 shows that even a complete local record can miss a fact about the whole network.

What a reader can infer still depends on the alternatives admitted. An explanation that insists on one outcome where two remain possible must give a reason to exclude one of the histories. A physical account must also say how a participant makes and retains the comparison. The contact rule supplies neither a clock nor a probability law, and a mathematical decoder alone supplies no physical act of reading.

## Appendix A. What existence alone supplies

Axiom A0 in §1 says that at least one candidate is actual. The domain $X$ may be empty before A0 is imposed. The witness comes with no specified internal structure, duration, relation or capacity for observation. These three propositions isolate the consequences relevant to the rest of the book.

**Proposition A.1 (Freedom of added data).** A0 excludes $\forall x\,\neg E(x)$. Fix $X,E$ satisfying A0, a type $D$ of further data and a test $P$ on $D$. Then

$$
(\forall d\in D,\;(\exists x\,E(x))\Rightarrow P(d))
\quad\Longleftrightarrow\quad \forall d\in D,\;P(d).
$$

There is a model of A0 with just one candidate, an empty binary relation and the identity update.

**Proof.** Apply universal denial to a witness. In the displayed equivalence supply the fixed witness in one direction and discard the premise in the other. On the one-element type take $E$ everywhere true. Every reading after any number of updates is the same. $\square$

This modest observation matters when $D$ is chosen. If it contains only reversible dynamics, reversibility has already entered through $D$. If it contains a silent singleton, A0 cannot by itself require any two responses to differ.

**Proposition A.2 (Persistence and identity).** Presence at one of two indices need not persist at the other. Presence at both need not give a common witness. Say that $E$ is closed under $R$ if $E(x)$ and $R(x,y)$ imply $E(y)$. Under A0, closure under **every** relation on $X$ is equivalent to $\forall x\,E(x)$. Even universal actuality and closure under an update permit merging.

**Proof.** On a singleton let actuality hold only at the first index. On two candidates, labelled by the same two indices, let actuality mean equality with the index. For closure use the universal relation from an actual witness to each candidate. The converse is immediate. A constant map on two actual candidates merges them. $\square$

**Proposition A.3 (Two limits of presence).** An observation $O$ admits a classifier of $E$ exactly when equal observations imply equivalent actuality predicates. For any index type of readings there is a family of readings that agrees everywhere on an actual and an inactual candidate. Further, if a score $f$ with values in an additive group respects logical equivalence and satisfies $f(p\lor q)=f(p)+f(q)$ for every $p,q$, then $f$ vanishes.

**Proof.** If a classifier exists, equal observations give the same answer. Conversely, classify an observed value as positive when it has an actual representative. The hypothesis makes this correct for every representative. For the example take two candidates, exactly one actual, and let every reading have the same value on both.

Finally, $p\lor p$ is logically equivalent to $p$. Hence

$$
 f(p)=f(p\lor p)=f(p)+f(p).
$$

Cancellation gives $f(p)=0$. Unrestricted additivity, including overlap, is essential here. $\square$

The first part of Proposition A.3 is the observation test of Theorem 2.3 applied to actuality. Reasoning about equality in a mathematical description does not give the objects described a means of comparison.

## Formal record

Unpack `what-present-relations-determine.zip` and open the folder of the same name. The paths below start in that folder, alongside the PDF.

| To find | Open |
|---|---|
| Reading and build instructions | `README.md` |
| A result by page and source line | `results.csv` |
| Previous and current result numbers | `proofs/addresses.tsv` |
| Written and formal parts of each proof | `proofs/README.md` |
| Lean statements and logical dependencies | `proofs/Statements.md` |
| Reproducible finite calculations | `examples/checks.py` |

The [statement index](proofs/Statements.md) links 36 numbered entries to 194 Lean theorem types. The [proof guide](proofs/README.md) identifies the additional written steps. A0 is a premise. The formalisation introduces no axiom asserting it.

For §5 the general formal criterion is expressed by kernel inclusion. The passage to row spans and the general rank calculation are given in the text. For the two readers in Proposition 8.3 the attained ranks and lower bounds are also proved in Lean. Theorem 6.3 uses supplied lists of prefix rows. For Theorem 6.4 the text justifies the first two row identities, the linear restrictions, distinctness of the exterior outputs as functions and the variation hypothesis from the contact model.

The Lean proofs check the contact words, classify the eight supplied short orders and extend the relevant identities to arbitrary histories. Section 7.1 shows that the eight exhaust the least counts. The companion program checks the divisions in §2.4, the matrices and ranks in §5, the contact trace and the finite examples of §§6–8. The [verification record](proofs/verification.json) covers a fresh kernel replay of 640 logical declarations in 31 modules, including definitions and generated declarations.

<!-- formal-companion-citation -->

The formal companion [8] contains the Lean sources, verification record and reproducible calculations.

## References

1. R. Backhouse and J. N. Oliveira. [On difunctions](https://doi.org/10.1016/j.jlamp.2023.100878). *Journal of Logical and Algebraic Methods in Programming* **134** (2023), 100878.
2. A. Nerode. [Linear automaton transformations](https://doi.org/10.1090/S0002-9939-1958-0135681-9). *Proceedings of the American Mathematical Society* **9** (1958), 541–544.
3. B. L. Joeris, S. Lundberg and R. M. McConnell. [O(m log n) split decomposition of strongly-connected graphs](https://doi.org/10.1016/j.dam.2009.10.008). *Discrete Applied Mathematics* **158** (2010), 779–799. [Authors’ PDF at Colorado State University](https://www.cs.colostate.edu/~rmm/splitDecomp2010.pdf#page=7), §2.3, pp. 7–8.
4. D. M. Donovan, T. S. Griggs, T. A. McCourt, J. Opršal and D. Stanovský. [Distributive and Anti-distributive Mendelsohn Triple Systems](https://doi.org/10.4153/CMB-2015-053-2). *Canadian Mathematical Bulletin* **59** (2016), 36–49.
5. A. N. Montanari, C. Duan, L. A. Aguirre and A. E. Motter. [Functional observability and target state estimation in large-scale networks](https://doi.org/10.1073/pnas.2113750119). *Proceedings of the National Academy of Sciences* **119** (2022), e2113750119.
6. M. Baglietto, G. Battistelli and L. Scardovi. [Active mode observability of switching linear systems](https://doi.org/10.1016/j.automatica.2007.01.006). *Automatica* **43** (2007), 1442–1449.
7. R. Anantharaman and V. Sule. [Observability of nonlinear dynamical systems over finite fields](https://arxiv.org/abs/2404.02336). arXiv:2404.02336 (2024).
8. S. Yaman, *What Present Relations Determine — Lean proofs and verification programs*, version 1.0.0 (2026). Zenodo, [10.5281/zenodo.25184290](https://doi.org/10.5281/zenodo.25184290). [Source repository](https://github.com/Mathematics-of-Relational-Organisation/what-present-relations-determine).

## Data availability

The contact lists, transition rules and matrices are specified in the text. Run `make examples` to reproduce the finite enumerations and rank checks in `examples/checks.py`, including the tests on all 243 assignments. No observations were collected.

[github.com/Mathematics-of-Relational-Organisation/what-present-relations-determine](https://github.com/Mathematics-of-Relational-Organisation/what-present-relations-determine)

The repository includes the manuscript, figure sources, Lean proofs, verification record and instructions for reproducing the checks. Start with `README.md`.

**Formal companion DOI**  [10.5281/zenodo.25184290](https://doi.org/10.5281/zenodo.25184290)

## Publication details

**Serdar Yaman** · [ORCID 0009-0005-8060-5126](https://orcid.org/0009-0005-8060-5126)

Volume I · Review edition · December 2026 · v1.0.0

**Manuscript DOI**  [10.5281/zenodo.25184162](https://doi.org/10.5281/zenodo.25184162)

**Authorship and use of AI**

Serdar Yaman developed the framework, chose the research questions and directed the work. He used large language models and AI agents extensively to develop and refine mathematical definitions, theorem statements and proofs, to produce the Lean formalisations and to draft and revise the text. The author takes responsibility for the mathematics, software and interpretations.

**Rights and permissions**

© 2026 Serdar Yaman. All rights reserved.

Readers may download and read this review edition for personal use. This permission excludes redistribution, republication and sale, including print-on-demand copies. Applicable legal exceptions and independent platform permissions remain unaffected.

Only the original Lean 4 and Python source code is licensed under Apache 2.0. Third-party material retains its own terms.
