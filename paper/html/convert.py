#!/usr/bin/env python3
"""LaTeX -> annotated web page for treschev-convergence.

  python3 convert.py                       writes paper/treschev-convergence.html
  python3 convert.py --main IN.tex OUT     only the text without notes (for tests)

Next to this file:
  parts/head.html     head, fonts, styles        parts/how.html      opening box
  parts/katex.html    embedded KaTeX             parts/figures.html  script of the figures
  notes/NN-name.html  reader's notes. The first line is an anchor:
      <!-- after: eq:md -->            after the display that carries this label
      <!-- after: st lem:avg -->       after the statement with this label
      <!-- after: proof lem:avg -->    after the first proof following the statement
      <!-- after: head sec:lean -->    after the heading with this label
      <!-- before: head s-Acknowledgements -->  before a heading (label, or id if there is no label)
      <!-- after: text SOME WORDS -->  after the paragraph or display containing these words of the .tex
      <!-- after: list SOME WORDS -->  after the whole list containing these words
In notes, parts/how.html and headings {{label}} becomes a link with the current number,
{{!label}} the number alone, {{title:Some heading}} a link to an unlabelled section. An unknown label, command or anchor stops the program.
"""
import re, sys, os, html, datetime, glob
HERE = os.path.dirname(os.path.abspath(__file__))
PAPER = os.path.dirname(HERE)
KIND = {'theorem': 'Theorem', 'proposition': 'Proposition', 'lemma': 'Lemma', 'corollary': 'Corollary', 'definition': 'Definition', 'remark': 'Remark'}

class Err(Exception): pass
def esc(s): return s.replace('&', '&amp;').replace('<', '&lt;').replace('>', '&gt;')

def group(s, i, o='{', c='}'):
    """s[i] == o; returns (content, index after the closing bracket)"""
    if i >= len(s) or s[i] != o: raise Err('expected %s at: %r' % (o, s[i:i+60]))
    d, j = 0, i
    while j < len(s):
        if s[j] == '\\': j += 2; continue
        if s[j] == o: d += 1
        elif s[j] == c:
            d -= 1
            if d == 0: return s[i+1:j], j + 1
        elif o == '[' and s[j] == '{': j = group(s, j)[1]; continue
        j += 1
    raise Err('unbalanced: %r' % s[i:i+60])

ACC = {("'", 'e'): 'é', ('`', 'e'): 'è', ("'", 'a'): 'á', ('`', 'a'): 'à', ('"', 'o'): 'ö', ('"', 'u'): 'ü', ('^', 'e'): 'ê', ("'", 'i'): 'í', ("'", 'o'): 'ó'}

class Conv:
    def __init__(self, tex):
        tex = re.sub(r'(?<!\\)%.*', '', tex)
        self.pre, body = tex.split('\\begin{document}')
        body = body.split('\\end{document}')[0]
        self.abstract = re.search(r'\\begin\{abstract\}(.*?)\\end\{abstract\}', body, re.S)[1].strip()
        body = body.split('\\maketitle')[1]
        self.body, bib = body.split('\\begin{thebibliography}{99}')
        self.bib = re.findall(r'\\bibitem\{(\w+)\}\s*(.*?)(?=\\bibitem|\\end\{thebibliography\})', bib, re.S)
        self.lab = {}      # label -> (kind, id, text)
        for n, (k, _) in enumerate(self.bib, 1): self.lab['bib:' + k] = ('bib', 'bib-' + k, str(n))
        self.nav, self.marks, self.unresolved = [], [], set()
        self.sec = self.sub = self.eq = self.thm = 0
        self.st = None; self.last = None

    # ---------- text ----------
    def link(self, l, plain=False):
        if l not in self.lab: raise Err('unknown label ' + l)
        k, i, t = self.lab[l]; t = '(%s)' % t if k in ('eq', 'item') else t
        return t if plain or self.nolink else '<a class="r" href="#%s">%s</a>' % (i, t)
    nolink = False

    def inline(self, s):
        out, i, n = [], 0, len(s)
        while i < n:
            c = s[i]
            if c == '$':
                j = s.index('$', i + 1); m = '<span class="m">%s</span>' % esc(s[i+1:j]); i = j + 1
                if i < n and s[i] in '.,;:)': m = '<span class="nb">%s%s</span>' % (m, s[i]); i += 1
                out.append(m)
            elif c == '~': out.append('<span class="nb"> </span>'); i += 1
            elif s.startswith('---', i): out.append('—'); i += 3
            elif s.startswith('--', i): out.append('–'); i += 2
            elif s.startswith('``', i): out.append('“'); i += 2
            elif s.startswith("''", i): out.append('”'); i += 2
            elif c == "'": out.append('’'); i += 1
            elif c == '`': out.append('‘'); i += 1
            elif c in '{}': i += 1
            elif c == '\\':
                m = re.match(r'\\([a-zA-Z]+)\*?|\\(.)', s[i:], re.S); w = m[1] or m[2]; i += m.end()
                if w in ("'", '`', '"', '^') :
                    if i < n and s[i] == '{': a, i = group(s, i)
                    else: a, i = s[i], i + 1
                    out.append(ACC[w, a]); continue
                if w in '_%&#$': out.append(esc(w)); continue
                if w == ' ': out.append(' '); continue
                if w == ',': out.append(' '); continue
                if w == '\\': out.append(' '); continue
                if w in ('qedhere', 'noindent', 'medskip', 'smallskip', 'bigskip'): continue
                if w == 'qed': out.append('<span class="qed">□</span>'); continue
                while w in ('label', 'eqref', 'ref', 'emph', 'textup', 'textbf', 'textit', 'lean', 'texttt', 'url', 'texorpdfstring', 'cite', 'cref', 'href', 'textrm') :
                    if w == 'cite':
                        opt = None
                        if s[i] == '[': opt, i = group(s, i, '[', ']')
                        a, i = group(s, i)
                        r = ', '.join(self.link('bib:' + k.strip()) for k in a.split(','))
                        out.append('[%s%s]' % (r, ', ' + self.inline(opt) if opt else '')); break
                    while s[i] in ' \n': i += 1
                    a, i = group(s, i)
                    if w == 'label': pass
                    elif w == 'eqref' or w == 'ref': out.append(self.link(a))
                    elif w in ('emph', 'textit'): out.append('<em>%s</em>' % self.inline(a))
                    elif w == 'textbf': out.append('<b>%s</b>' % self.inline(a))
                    elif w == 'textup': out.append('<span class="lb">%s</span>' % self.inline(a))
                    elif w == 'textrm': out.append(self.inline(a))
                    elif w in ('lean', 'texttt'): out.append('<code>%s</code>' % self.inline(a).replace('’', "'"))
                    elif w == 'url': out.append('<a href="%s">%s</a>' % (esc(a), esc(a)))
                    elif w == 'href': b, i = group(s, i); out.append('<a href="%s">%s</a>' % (esc(a), self.inline(b)))
                    elif w == 'texorpdfstring': b, i = group(s, i); out.append(self.inline(a))
                    break
                else: raise Err('unknown command \\%s near %r' % (w, s[max(0, i-40):i+40]))
            else: out.append(esc(c)); i += 1
        return re.sub(r'\.<span class="qed">', '.<span class="qed">', ''.join(out))

    # ---------- displays ----------
    def rows(self, s):
        r, d, i, b = [], 0, 0, 0
        for m in re.finditer(r'\\begin\{|\\end\{|\\\\(?:\[[^\]]*\])?|\\left\b|\\right\b|\\.|[{}]', s):
            t = m[0]
            if t in ('{', '\\begin{'): d += t == '{' or 1
            elif t == '\\end{': d -= 1
            elif t == '}': d -= 1
            elif t.startswith('\\\\') and d == 0: r.append(s[b:m.start()]); b = m.end()
            # \begin{ and \end{ open one more brace, closed by the following }
            if t == '\\begin{': d += 1
            if t == '\\end{': d += 1
        r.append(s[b:]); return r

    def display(self, env, s, start):
        s = s.replace('\\qedhere', '')
        ids, labs = [], []
        if env in ('[', 'equation*'): t = s.strip()
        elif env == 'equation':
            t = self.label(s, ids).strip() + '\n\\tag{%d.%d}' % (self.sec, self.eq)
        elif env in ('gather', 'align'):
            rr = []
            for r in self.rows(s):
                if '\\notag' in r or '\\nonumber' in r: rr.append(re.sub(r'\\notag|\\nonumber', '', r).strip()); continue
                rr.append(self.label(r, ids).strip() + '\\tag{%d.%d}' % (self.sec, self.eq))
            t = '\\begin{%s}%s\\end{%s}' % (env, '\\\\'.join(rr), env)
        elif env in ('gather*', 'align*'): t = '\\begin{%s}%s\\end{%s}' % (env, s.strip(), env)
        elif env == 'multline*':
            r = self.rows(s); t = '\\begin{aligned}&' + r[0] + ''.join('\\\\&\\qquad ' + x for x in r[1:]) + '\\end{aligned}'
        else: raise Err('display ' + env)
        numbered = env in ('equation', 'gather', 'align')
        anc = ''.join('<span id="%s" class="anc"></span>' % i for i in ids)
        return '<div class="M"%s>%s<div class="m d">%s</div></div>' % (' data-eq=1' if numbered else '', anc, esc(t))

    def label(self, s, ids):
        self.eq += 1
        for l in re.findall(r'\\label\{([^}]*)\}', s):
            i = l.replace(':', '-'); ids.append(i); self.setlab(l, 'eq', i, '%d.%d' % (self.sec, self.eq))
        return re.sub(r'\\label\{[^}]*\}', '', s)

    def setlab(self, l, *v):
        if self.first and l in self.lab: raise Err('duplicate label ' + l)
        self.lab[l] = v

    # ---------- blocks ----------
    TOK = re.compile(r'\\begin\{([a-z]+\*?)\}|\\\[|\\(sub)?section(\*?)\{|\n[ \t]*\n\s*')

    def blocks(self, s, lead='', tight=False):
        """lead: html put at the start of the first paragraph. Returns html; every block is followed by a mark."""
        out, i, cont, buf = [], 0, False, []
        def flush():
            nonlocal lead, cont
            raw = ''.join(buf); buf.clear(); t = raw.strip()
            if t or lead:
                x = self.inline(t)
                if cont and x == '<span class="qed">□</span>': out.append('<p class="c">%s</p>' % x)
                else: out.append('<p%s>%s%s</p>' % (' class=c' if cont else '', lead, x))
                out.append(self.mark('text', raw)); lead = ''
        while i < len(s):
            m = self.TOK.search(s, i)
            if not m: buf.append(s[i:]); break
            buf.append(s[i:m.start()]); i = m.end(); t = m[0]
            if t[0] == '\n': flush(); cont = False
            elif t == '\\[':
                j = s.index('\\]', i); flush(); out.append(self.display('[', s[i:j], i)); out.append(self.mark('text', s[i:j])); i = j + 2; cont = True
            elif 'section' in t:
                a, i = group(s, i - 1); flush(); cont = False
                m2 = re.match(r'\s*\\label\{([^}]*)\}', s[i:]); l = m2 and m2[1]
                if m2: i += m2.end()
                out.append(self.heading(a, bool(m[2]), m[3], l))
            else:
                env = m[1]; e = '\\end{%s}' % env; d, j = 1, i
                while d:
                    q = re.compile(r'\\(begin|end)\{%s\}' % re.escape(env)).search(s, j)
                    if not q: raise Err('no end of ' + env)
                    d += 1 if q[1] == 'begin' else -1; j = q.end()
                c = s[i:j - len(e)]; i = j; flush()
                if env in KIND: out.append(self.statement(env, c)); cont = False
                elif env == 'proof': out.append(self.proof(c)); cont = False
                elif env == 'enumerate': out.append(self.enum(c)); out.append(self.mark('list', c)); cont = True
                elif env == 'center': out.append(self.blocks(c)); cont = True
                elif env == 'tabular': out.append(self.table(c)); cont = True
                else:
                    out.append(self.display(env, c, i)); labs = re.findall(r'\\label\{([^}]*)\}', c)
                    out.append(''.join(self.mark(l) for l in labs) + self.mark('text', c)); cont = True
        flush()
        return ''.join(o if o.startswith('\0') else o + '\n' for o in out if o)

    def mark(self, kind, raw=''):
        self.marks.append((kind, re.sub(r'\s+', ' ', raw).strip())); return '\0%d\0' % (len(self.marks) - 1)

    def heading(self, a, sub, star, l):
        if star: i, no = 's-' + re.sub(r'\W+', '-', a), ''
        elif sub: self.sub += 1; i, no = 's%d-%d' % (self.sec, self.sub), '%d.%d' % (self.sec, self.sub)
        else: self.sec += 1; self.sub = self.eq = self.thm = 0; i = 's%d' % self.sec; no = str(self.sec)
        if l: self.setlab(l, 'sec', i, no)
        self.lab['title:' + a] = ('sec', i, no)
        x = self.inline(a); self.nolink = True; y = self.inline(a).replace('<span class="nb"> </span>', ' '); self.nolink = False
        self.nav.append('<a class="%s" href="#%s">%s%s</a>' % ('h3' if sub else 'h2', i, no + ' ' if no else '', y))
        h = 'h3' if sub else 'h2'
        return self.mark('pre ' + (l or i)) + '<%s id="%s">%s%s</%s>' % (h, i, '<span class="no">%s.</span> ' % no if no else '', x, h) + self.mark('head ' + (l or i))

    def statement(self, env, c):
        self.thm += 1; no = '%d.%d' % (self.sec, self.thm); i = '%s-%d-%d' % (env[:3], self.sec, self.thm); opt = ''
        m = re.match(r'\s*\[', c)
        if m: o, j = group(c, m.end() - 1, '[', ']'); opt = ' <span>(%s)</span>' % self.inline(o); c = c[j:]
        m = re.match(r'\s*\\label\{([^}]*)\}', c); l = None
        if m: l = m[1]; c = c[m.end():]; self.setlab(l, 'thm', i, no)
        b = self.blocks(c.strip(), lead='<b class="hd">%s %s%s.</b> ' % (KIND[env], no, opt))
        self.st = l or i
        return '<div class="st %s" id="%s">%s</div>' % (env, i, self.inner(b)) + self.mark('st ' + self.st)

    def inner(self, b): return re.sub(r'\0(\d+)\0', self.demote, b)
    def demote(self, m):  # an anchor inside a statement, list or proof stays usable
        return m[0]

    def proof(self, c):
        m = re.match(r'\s*\[', c); name = 'Proof'
        if m: name, j = group(c, m.end() - 1, '[', ']'); c = c[j:]; name = self.inline(name)
        here = '\\qedhere' in c; c = c.strip()
        ends = re.search(r'(\\\]|\\end\{\w+\*?\})$', c)
        b = self.blocks(c if here or ends else c + ' \\qed', lead='<em class="pf">%s.</em> ' % name)
        if here or ends: b += '<p class="c"><span class="qed">□</span></p>'
        return '<div class="proof">%s</div>' % b + self.mark('proof ' + str(self.st))

    def enum(self, c):
        o = ''
        m = re.match(r'\s*\[', c); f = '(\\arabic*)'
        if m:
            o, j = group(c, m.end() - 1, '[', ']'); c = c[j:]
            f = re.search(r'label=(\{.*?\}\}?|[^,\]]*)|$', o)[1] or f; f = re.sub(r'\\textup|[{}]', '', f)
        items = []; d = 0; b = None
        for m in re.finditer(r'\\begin\{enumerate\}|\\end\{enumerate\}|\\item\b', c):
            if m[0] == '\\item':
                if d == 0:
                    if b is not None: items.append(c[b:m.start()])
                    b = m.end()
            else: d += 1 if 'begin' in m[0] else -1
        items.append(c[b:]); out = []; a = re.search(r'start=(\d+)', o); a = int(a[1]) if a else self.lastn + 1 if 'resume' in o else 1
        for n, it in enumerate(items, a):
            self.lastn = n
            it = it.strip(); idt = ''; m = re.match(r'\\label\{([^}]*)\}', it)
            t = f.replace('\\arabic*', str(n)).replace('\\alph*', chr(96 + n)).replace('\\roman*', ['i', 'ii', 'iii', 'iv', 'v', 'vi', 'vii'][n-1])
            if m: it = it[m.end():].strip(); idt = ' id="%s"' % m[1]; self.setlab(m[1], 'item', m[1], t.strip('()'))
            out.append('<li%s><span class="lb">%s</span><div>%s</div></li>' % (idt, t, self.blocks(it)))
        return '<ol class="en">%s\n</ol>' % '\n'.join(out)

    def table(self, c):
        c = c[group(c, 0)[1]:]; c = re.sub(r'\\(top|mid|bottom)rule', '', c); rows = [r for r in c.split('\\\\') if r.strip()]
        return '<div class="scroll"><table>%s\n</table></div>' % '\n'.join('<tr>%s</tr>' % ''.join('<td>%s</td>' % self.inline(x.strip()) for x in re.split(r'(?<!\\)&', r)) for r in rows)

    def arg(self, name, s):
        i = s.index('\\' + name) + len(name) + 1
        if s[i] == '[': i = group(s, i, '[', ']')[1]
        return group(s, i)[0]

    def run(self):
        # first pass collects the labels: forward references are given a dummy value
        real = self.link; self.link = lambda l, plain=False: ''; self.first = True; self.blocks(self.body)
        self.link = real; self.first = False; self.nav, self.marks = [], []; self.sec = self.sub = self.eq = self.thm = 0
        main = self.blocks(self.body)
        g = lambda k: self.inline(self.arg(k, self.pre))
        title = re.sub(r' +', ' ', self.inline(self.arg('title', self.pre).replace('\\\\', ' ')).replace('\n', ' '))
        date = self.arg('date', self.pre)
        if date.strip() == '\\today': d = datetime.date.today(); date = d.strftime('%B ') + '%d, %d' % (d.day, d.year)
        head = '<h1>%s</h1>\n<p class="by">%s, %s · annotated web version of the <a href="treschev-convergence.pdf">PDF</a></p>\n' % (title, g('author'), date)
        dot = lambda t: t.rstrip('.') + '.'
        ab = '<div class="abs" id="abstract"><p><b class="hd">Abstract.</b> %s</p>\n<p>%s <em>Mathematics Subject Classification.</em> %s</p><p><em>Key words and phrases.</em> %s</p></div>' % (
            self.inline(self.abstract), re.search(r'\\subjclass\[(\d+)\]', self.pre)[1], dot(g('subjclass')), dot(g('keywords')))
        refs = '<h2 id="refs">References</h2><ol class="en bib">%s\n</ol>' % '\n'.join('<li id="bib-%s"><span class="lb">[%d]</span><div>%s</div></li>' % (k, n, self.inline(t.strip())) for n, (k, t) in enumerate(self.bib, 1))
        self.nav.append('<a class="h2" href="#refs">References</a>')
        return head, ab, main, refs

    def fill(self, t):
        t = re.sub(r'\{\{(!?)([^{}]+)\}\}', lambda m: self.link(m[2], bool(m[1])), t)
        # punctuation after a formula stays on its line
        return re.sub(r'(?<!<span class="nb">)(<span class="m">[^<]*</span>)([.,;:)])(?=\s|<)', r'<span class="nb">\1\2</span>', t)

    def insert(self, main, notes):
        for path in notes:
            t = open(path).read(); m = re.match(r'<!-- (?:after|before): (.*?) -->\s*', t)
            if not m: raise Err('no anchor in ' + path)
            a = m[1]; a = a.replace('head ', 'pre ', 1) if t.startswith('<!-- before') else a; note = self.fill(t[m.end():].strip())
            if a.startswith(('text ', 'list ')): w = a[5:]; k = [n for n, (q, r) in enumerate(self.marks) if q == a[:4] and w in r]
            else: k = [n for n, (q, r) in enumerate(self.marks) if q == a]
            if len(k) != 1: raise Err('%s: anchor %r found %d times' % (os.path.basename(path), a, len(k)))
            z = '\0%d\0' % k[0]
            if main.count(z) != 1: raise Err('anchor lost')
            p = main.index(z) + len(z)
            # a paragraph interrupted by a note goes on as a new one
            rest = re.sub(r'^((?:\0\d+\0|\s)*)<p class=c>', r'\1<p>', main[p:])
            main = main[:p] + '\n\n' + note + '\n' + rest
        return main

def clean(s): return re.sub(r'\0\d+\0', '', s)

if __name__ == '__main__':
    if len(sys.argv) > 1 and sys.argv[1] == '--main':
        c = Conv(open(sys.argv[2]).read()); h, a, m, r = c.run()
        open(sys.argv[3], 'w').write(h + a + clean(m) + r); sys.exit()
    c = Conv(open(PAPER + '/treschev-convergence.tex').read()); h, a, m, r = c.run()
    P = lambda n: open(os.path.join(HERE, 'parts', n)).read()
    notes = sorted(glob.glob(os.path.join(HERE, 'notes', '*.html')), reverse=True)
    m = clean(c.insert(m, notes))
    page = (P('head.html') + '</style></head><body><div class="wrap">\n<nav aria-label="Contents"><details open id="toc"><summary>Contents</summary>'
            + ''.join(c.nav) + '</details></nav>\n<main>\n' + h + c.fill(P('how.html')) + a + m + r + '\n</main></div><div id="tip"></div><div id="pop"></div>\n'
            + P('katex.html') + c.fill(P('figures.html')))
    ids = re.findall(r'\bid="([^"${]+)"', page[page.index('<main>'):page.index('</main>')]); dup = {i for i in ids if ids.count(i) > 1}
    if dup: raise Err('duplicate ids: %s' % dup)
    out = PAPER + '/treschev-convergence.html'
    open(out, 'w').write(page); print('%s: %d bytes, %d notes, sections 1-%d' % (out, len(page.encode()), len(notes), c.sec))
