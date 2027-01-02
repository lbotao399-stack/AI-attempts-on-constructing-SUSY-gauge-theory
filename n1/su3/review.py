"""Produce an offline index for the exact current gate receipts."""
from contextlib import redirect_stdout
from html import escape
from io import StringIO
from pathlib import Path
import argparse
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
import score


def make_page():
    weights, scope = score.catalog()
    subs = score.load("submissions.json")
    reviews = score.load("decisions.json")
    accepted, proposed, receipts = score.evaluate(weights, subs, reviews)
    order = list(receipts) + [k for k in weights if k not in receipts]
    total = lambda keys: f"{float(sum(weights[k] for k in keys)):.3f}"
    page = ["""<!doctype html>
<html lang="zh-CN"><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>SU(3) · N=1 SYM 迁移复核</title>
<style>
*{box-sizing:border-box}body{margin:auto;max-width:68rem;padding:2rem 5%;background:#fbfaf6;color:#183746;
font:16px/1.65 system-ui,sans-serif}h1,h2,p{margin:.5em 0}a{color:#006760;text-underline-offset:.18em}
nav{display:flex;flex-wrap:wrap;gap:1em;align-items:center}input,select{font:inherit;border:1px solid #829495;
color:inherit;background:white;padding:.35rem .6rem;border-radius:.3rem;max-width:100%}
article{border-top:1px solid #c6d5d1;padding-block:.65rem;scroll-margin:1em}
article:target{border-left:.25rem solid #d18838;padding-left:1em}
summary{cursor:pointer;font-weight:600}b{font-variant-numeric:tabular-nums}
small{font-size:.875em;color:#38535c}code,.clauses{overflow-wrap:anywhere}
.clauses{white-space:pre-wrap;margin-block:1rem;padding:1rem;background:#f1f4f1}
.tabs{display:flex;flex-wrap:wrap;gap:.3rem 1rem}.badge{color:#8a4a09}.yes{color:#116744}
</style><body><header><small>N=1 SYM　/　SU(3)　/　Adjoint overlap　/　v1.0</small>
<h1>迁移复核索引</h1>""",
            f"<h2>独立复核 {total(accepted)} / 100　·　候选覆盖 {total(proposed)} / 100</h2>",
            f"<p>已通过 {len(accepted)} 项，共 {len(weights)} 项。候选覆盖包含已通过的项目。"
            "复核要求逐条核对假设、公式和适用范围。有限检查只检验各自执行的算例。</p>",
            '<nav><a href="REVIEW.zh.md">中文复核指南</a><a href="CONTRACT.md">计分约定</a>'
            '<a href="proofs/join.md">构造与依赖顺序</a>'
            '<a href="proofs/sources.md">引用版本</a><a href="README.md">阅读指南</a>'
            '<a href="decisions.json">复核记录</a></nav></header>',
            """<p>以下按证明依赖排序。点开可见原始条款、迁移条件和相应文件。原始条款沿用 SU(2) 的记号，按计分约定解释。</p>
<nav><input id="query" type="search" placeholder="编号、文件或英文关键词" aria-label="筛选条款">
<select id="group" aria-label="章节"><option value="">全部章节</option>"""]
    groups = ["调节与源", "反射与标定", "逐层积分", "极限与重构", "Ward 恒等式", "超荷与真空"]
    page.extend(f'<option value="{prefix}">{prefix} · {name}</option>'
                for prefix, name in zip(score.BUDGET, groups))
    page.append('<input id="pending" type="checkbox"><label for="pending">只看尚未通过的项目</label>'
                '<small id="count"></small></nav><main>')
    for key in order:
        gate = scope[key][-1]
        entry = subs.get(key, {})
        state = ("已通过" if key in accepted else "存在异议" if key in reviews
                 and reviews[key]["verdict"] == "reopen" else "候选" if key in proposed else "待补")
        out = StringIO()
        with redirect_stdout(out):
            score.show_gate(scope, key)
        page.append(f'<article id="{key}" data-ok="{int(key in accepted)}"><details>'
                    f'<summary><span class="{"yes" if key in accepted else "badge"}">{state}</span>'
                    f'　{key}　{escape(gate["title"])}　<small>{weights[key]} 分</small></summary>'
                    f'<p lang="en">{escape(entry.get("section",""))}</p>')
        page.append('<div class="tabs"><b>证据</b>')
        for name in entry.get("files", {}):
            page.append(f'<a href="proofs/{escape(name)}">{escape(name)}</a>')
        page.append('</div><div class="tabs"><b>上游</b>')
        for k in entry.get("requires", []):
            page.append(f'<a href="#{k}">{k}</a>')
        if not entry.get("requires"):
            page.append("无")
        page.append(f'</div><div lang="en" class="clauses">{escape(out.getvalue())}</div>')
        if key in reviews:
            review = reviews[key]
            page.append(f'<a href="reviews/{escape(review["file"])}">{escape(review["reviewer"])}'
                        f' · {review["type"]} · {review["verdict"]}</a>')
        page.append(f'<small>{escape(entry.get("author",""))}　'
                    f'<a href="#{key}">#{key}</a><br><code>{receipts.get(key,"")}</code></small>'
                    '</details></article>')
    page.append(r"""</main><script>
const el=id=>document.getElementById(id);
const rows=[...document.querySelectorAll("article")];
function filter(){
 const needles=el("query").value.toLowerCase().split(/\s+/);
 let n=0;
 for(const row of rows){
   row.hidden=(!row.id.startsWith(el("group").value) ||
     (el("pending").checked && row.dataset.ok==="1") ||
     !needles.every(x=>row.textContent.toLowerCase().includes(x)));
   n+=row.hidden?0:1;
 }
 el("count").textContent=n+" 项";
}
function jump(){
 const row=el(location.hash.slice(1));
 if(!row || row.tagName!=="ARTICLE")return;
 if(row.hidden){
   el("group").value=el("query").value="";el("pending").checked=false;filter();
 }
 row.querySelector("details").open=true;row.scrollIntoView();
}
for(const id of ["group","query","pending"])el(id).addEventListener("input",filter);
window.addEventListener("hashchange",jump);filter();jump();
</script></body></html>""")
    return "\n".join(page)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("name", nargs="?", default="review.html", help="HTML filename beside score.py")
    arg = parser.parse_args()
    if Path(arg.name).name != arg.name or Path(arg.name).suffix != ".html":
        parser.error("use an HTML filename without a directory")
    target = ROOT / arg.name
    if target.is_symlink():
        parser.error("refusing symlink")
    target.write_text(make_page(), encoding="utf-8")
    print(target)
