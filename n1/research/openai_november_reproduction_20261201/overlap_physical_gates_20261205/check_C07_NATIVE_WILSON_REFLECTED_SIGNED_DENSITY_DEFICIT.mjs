// Exact integral pair bookkeeping and rational quaternion reflection checks.
let count=0;const T=x=>{if(!x)throw Error("test "+count);count++};
const min=(a,b)=>a<b?a:b, max=(a,b)=>a>b?a:b, ab=a=>a<0n?-a:a;
for(let a=0n;a<=12n;a++)for(let b=0n;b<=12n;b++)
for(let x=-13n;x<=13n;x++)for(let y=-13n;y<=13n;y++){
 if ((!a&&x)||(!b&&y)) continue;
 const D=max(1n,max(a,b)), opp=x*y<0n;
 const t=opp?min(D*(a<=b?ab(x):ab(y)),min(a,b)*(a<=b?ab(y):ab(x))):0n;
 const m=min(ab(x),ab(y));
 const loss=opp?m*D-t:0n;
 T((ab(x)+ab(y))*D-2n*t===ab(x+y)*D+2n*loss);
 T(0n<=loss&&loss<=(opp?m*(D-min(a,b)):0n));
 if (opp){T(m*min(a,b)<=t&&t<=m*D);}
}
const dot=(x,y)=>x.reduce((z,a,i)=>z+a*y[i],0n);
for(let k=1n;k<=14n;k++)for(let l=-8n;l<=8n;l++)for(let m=-8n;m<=8n;m++){
 const u=[k,l,m,k-l],q=[l,m,k,l+m], d=dot(u,u);
 const Sq=q.map((x,i)=>2n*dot(q,u)*u[i]-d*x);
 const S2=Sq.map((x,i)=>2n*dot(Sq,u)*u[i]-d*x);
 T(dot(Sq,u)===d*dot(q,u));T(dot(Sq,Sq)===d*d*dot(q,q));T(S2.every((x,i)=>x===d*d*q[i]));
}
console.log(count+" exact checks for cross-flow, deficit and Wilson-preserving staple reflection");
