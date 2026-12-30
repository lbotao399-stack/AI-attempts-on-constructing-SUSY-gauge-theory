// Exact signed-axis invariant counts for scalar relative jets on q ⊗ U, U=(3/2,0).
function perms(a){return a.length===0?[[]]:a.flatMap((v,j)=>perms(a.filter((_,i)=>i!==j)).map(w=>[v,...w]));}
function sg(p){let n=0;for(let i=0;i<p.length;i++)for(let j=i+1;j<p.length;j++)if(p[i]>p[j])n++;return (-1)**n;}
function expList(k){let a=[];for(let i=0;i<=k;i++)for(let j=0;j<=k-i;j++)for(let l=0;l<=k-i-j;l++)a.push([i,j,l,k-i-j-l]);return a;}
function trSym(p,s,k){return expList(k).filter(e=>p.every((v,j)=>e[j]===e[v])).reduce((a,e)=>a+s.reduce((v,x,j)=>v*x**e[j],1),0);}
const basis=[[[0,1,1],[2,3,1]],[[0,2,1],[1,3,-1]],[[0,3,1],[1,2,1]]];
function field(p,s){let t=Array.from({length:3},()=>[0,0,0]);
for(let i=0;i<3;i++)for(const [a,b,c] of basis[i]){let pa=p[a],pb=p[b],sign=c*s[a]*s[b]*(pa<pb?1:-1);if(pa>pb)[pa,pb]=[pb,pa];for(let j=0;j<3;j++)for(const [u,v,w] of basis[j])if(pa===u&&pb===v)t[j][i]+=sign*w;}
return t.map(r=>r.map(v=>v/2));}

const mon=expList(4), groups=[];for(const p of perms([0,1,2,3]))for(let m=0;m<16;m++){const s=p.map((_,i)=>((m>>i)&1)?-1:1);if(s.reduce((a,b)=>a*b,sg(p))!==1)continue;groups.push([p,s,field(p,s)]);}
function proj(i,j,e){let out={};for(const [p,s,D] of groups){const f=[0,0,0,0];e.forEach((v,a)=>f[p[a]]=v);const sign=s.reduce((v,x,a)=>v*x**e[a],1);
for(let u=0;u<3;u++)for(let v=u;v<3;v++){const c=(i===j?3*D[u][i]*D[v][i]-(u===v?1:0):D[u][i]*D[v][j]+D[u][j]*D[v][i])*sign;if(c){let key=u+""+v+":"+f.join("");out[key]=(out[key]||0)+c;}}}
return Object.fromEntries(Object.entries(out).filter(([k,v])=>v));}
for(const [i,j] of [[0,0],[0,1]]){let got=false;for(const e of mon){let p=proj(i,j,e);if(Object.keys(p).length){console.log(JSON.stringify({i,j,e,p}));got=true;break;}}if(!got)console.log("NONE")}

