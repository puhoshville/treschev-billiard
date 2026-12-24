// Called by check.py: reads [[formula, display], ...] from stdin and parses each with the embedded KaTeX.
const fs = require('fs'), path = require('path'), part = n => fs.readFileSync(path.join(__dirname, 'parts', n), 'utf8');
const m = { exports: {} };
new Function('module', 'exports', part('katex.html').replace(/^<script>/, '').replace(/<\/script>\s*$/, ''))(m, m.exports);
const macros = eval('(' + part('figures.html').match(/const MACROS = (\{.*?\});/)[1] + ')');
const L = JSON.parse(fs.readFileSync(0, 'utf8')); let bad = 0;
for (const [t, displayMode] of L)
  try { m.exports.renderToString(t, { displayMode, macros: { ...macros }, strict: 'error', throwOnError: true }); }
  catch (e) { bad++; console.log(t.slice(0, 200), '=>', e.message.slice(0, 200)); }
console.log(L.length, 'formulas,', bad, 'bad'); process.exit(bad ? 1 : 0);
