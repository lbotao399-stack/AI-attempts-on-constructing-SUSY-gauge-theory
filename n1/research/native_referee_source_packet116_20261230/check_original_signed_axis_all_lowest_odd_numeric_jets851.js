// Exact signed-axis invariant counts for scalar relative jets on q ⊗ U, U=(3/2,0).
function perms(a){return a.length===0?[[]]:a.flatMap((v,j)=>perms(a.filter((_,i)=>i!==j)).map(w=>[v,...w]));}
function sg(p){let n=0;for(let i=0;i<p.length;i++)for(let j=i+1;j<p.length;j++)if(p[i]>p[j])n++;return (-1)**n;}
function expList(k){let a=[];for(let i=0;i<=k;i++)for(let j=0;j<=k-i;j++)for(let l=0;l<=k-i-j;l++)a.push([i,j,l,k-i-j-l]);return a;}
function trSym(p,s,k){return expList(k).filter(e=>p.every((v,j)=>e[j]===e[v])).reduce((a,e)=>a+s.reduce((v,x,j)=>v*x**e[j],1),0);}
const basis=[[[0,1,1],[2,3,1]],[[0,2,1],[1,3,-1]],[[0,3,1],[1,2,1]]];
function field(p,s){let t=Array.from({length:3},()=>[0,0,0]);
for(let i=0;i<3;i++)for(const [a,b,c] of basis[i]){let pa=p[a],pb=p[b],sign=c*s[a]*s[b]*(pa<pb?1:-1);if(pa>pb)[pa,pb]=[pb,pa];for(let j=0;j<3;j++)for(const [u,v,w] of basis[j])if(pa===u&&pb===v)t[j][i]+=sign*w;}
return t.map(r=>r.map(v=>v/2));}
let sums={0:[0,0,0,0],2:[0,0,0,0],4:[0,0,0,0]},n=0;
for(const p of perms([0,1,2,3]))for(let m=0;m<16;m++){const s=p.map((_,i)=>((m>>i)&1)?-1:1);if(s.reduce((a,b)=>a*b,sg(p))!==1)continue;n++;
const t=field(p,s);if(t.some(r=>r.filter(x=>Math.abs(x)===1).length!==1||r.some(x=>!Number.isInteger(x))))throw "bad selfdual";
const v=t.reduce((a,r,i)=>a+r[i],0);const tr2=t.reduce((a,r,i)=>a+r.reduce((b,x,j)=>b+x*t[j][i],0),0);const w=(v*v+tr2)/2-1;
for(const k of [0,2,4]){const c=trSym(p,s,k);sums[k][0]+=c*v;sums[k][1]+=c*w;sums[k][2]+=c;sums[k][3]+=c*(trSym(p,s,2)-1);}}
if(n!==192)throw "bad group";
for(const k of [0,2,4]){const d=sums[k].map(x=>x/n);if(d.some(x=>!Number.isInteger(x)))throw "noninteger";console.log(JSON.stringify({k,spin1:d[0],spin2:d[1],scalar:d[2],mixed11:d[3]}));}
