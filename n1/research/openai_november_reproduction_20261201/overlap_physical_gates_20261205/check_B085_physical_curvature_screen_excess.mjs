// Exact stiffness square and noncommuting rational trace derivative at a physical screen.
const p=1009,m=x=>((x%p)+p)%p,iv=x=>{x=m(x);if(!x)throw Error('zero');let r=1;for(let n=p-2;n;n>>=1,x=m(x*x))if(n&1)r=m(r*x);return r;};
const tr=a=>a[0].map((_,j)=>a.map(r=>r[j])),dg=(...a)=>a.map((x,i)=>a.map((_,j)=>i===j?x:0)),trace=A=>m(A.reduce((s,r,j)=>s+r[j],0));
const ad=(a,b,c=1)=>a.map((r,i)=>r.map((x,j)=>m(x+c*b[i][j]))),sc=(a,c)=>a.map(r=>r.map(x=>m(x*c))),mm=(...a)=>a.reduce((u,b)=>u.map(r=>tr(b).map(c=>m(r.reduce((s,x,j)=>s+x*c[j],0)))));
function inv(a){let n=a.length,b=a.map((r,i)=>r.concat(r.map((_,j)=>i===j?1:0)));for(let i=0;i<n;i++){let j=b.findIndex((r,k)=>k>=i&&r[i]);if(j<0)return null;[b[i],b[j]]=[b[j],b[i]];const x=iv(b[i][i]);b[i]=b[i].map(v=>m(x*v));for(let k=0;k<n;k++)if(k!==i){let u=b[k][i];b[k]=b[k].map((v,l)=>m(v-u*b[i][l]));}}return b.map(r=>r.slice(n));}
let n=0;
function eq(a,b){if(Array.isArray(a)){a.forEach((x,i)=>eq(x,b[i]));return;}if(m(a-b))throw Error("not equal "+[a,b,n]);n++;}
const I=dg(1,1,1);
for(let j=0;j<=13;j++)for(let l=1;l<=9;l++)for(let r=3;r<=11;r++)for(let q=1;q<=4;q++){
 const D=[[j,l,r],[-l,r,j],[r,j,-l]],P=dg(1,0,0),a=iv(r+j+1),A=ad(D,P,a);
 const left=ad(ad(sc(mm(tr(A),A),2),P,m(2*a*a)),mm(tr(D),D),-1),V=ad(D,P,m(2*a));
 eq(left,mm(tr(V),V));
 const U=[[l,j,0],[j,r,l],[0,l,j+r]],B=ad(ad(mm(tr(A),A),P,m(a*a)),U,iv(q+1)),c=iv(l+q);
 const S=inv(B),T=inv(ad(I,B,c));if(!S||!T)continue;
 const k=2*q,Tp=[I];for(let i=1;i<=k+1;i++)Tp.push(mm(Tp[i-1],T));
 let d=sc(mm(S,U,S,Tp[k]),-1);
 for(let i=0;i<k;i++)d=ad(d,mm(S,Tp[i+1],U,Tp[k-i]),-c);
 eq(trace(d),m(-trace(mm(U,ad(mm(S,S,Tp[k]),mm(S,Tp[k+1]),m(c*k))))));
}
console.log(n+" exact physical stiffness and noncommuting curvature-return trace checks");
