// Exact normalized S^3 degree-eight rule in Q(phi), phi^2=phi+1.
const Z=[0n,0n],U=[1n,0n],PHI=[0n,1n],PIM=[-1n,1n];
const neg=x=>x.map(v=>-v),mul=([a,b],[c,d])=>[a*c+b*d,a*d+b*c+b*d],add=(a,b)=>a.map((x,i)=>x+b[i]);
function pow(x,n){let z=U;for(let j=0;j<n;j++)z=mul(z,x);return z;}
const P=[0,1,2,3],q=[];
for(let i=0;i<4;i++)for(let sg of [-1n,1n])q.push(P.map(j=>j===i?[2n*sg,0n]:Z));
for(let b=0;b<16;b++)q.push(P.map(j=>b>>j&1?U:neg(U)));
function perms(x){return x.length===0?[[]]:x.flatMap((a,i)=>perms(x.filter((_,j)=>j!==i)).map(r=>[a,...r]));}
const ev=perms(P).filter(p=>p.reduce((a,v,i)=>a+p.slice(i+1).filter(w=>v>w).length,0)%2===0);
for(const p of ev)for(let s=0;s<8;s++){const x=[Z,U,PHI,PIM].map((v,i)=>i&&s>>(i-1)&1?neg(v):v);q.push(p.map(i=>x[i]));}
const df=n=>{let z=1n;for(let x=n;x>0;x-=2)z*=BigInt(x);return z;};
function mom(ds){
 if(ds.some(d=>d%2))return [0n,1n];
 let p=ds.reduce((a,d)=>a*df(d-1),1n),n=ds.reduce((s,d)=>s+d,0)/2,q=1n;
 for(let j=0;j<n;j++)q*=BigInt(4+2*j);
 return [p,q];
}
let checks=0;
for(let d=0;d<=8;d++)for(let a=0;a<=d;a++)for(let b=0;b<=d-a;b++)for(let c=0;c<=d-a-b;c++){
 const v=[a,b,c,d-a-b-c],h=q.reduce((a,y)=>add(a,y.reduce((z,x,i)=>mul(z,pow(x,v[i])),U)),Z),[p,r]=mom(v);
 if(h[1]!==0n||h[0]*r!==120n*(2n**BigInt(d))*p)throw Error("S3 exact cubature monomial mismatch "+v.join());
 checks++;
}

let repro=0;
for(let a=0;a<=4;a++)for(let b=0;b<=4-a;b++)for(let c=0;c<=4-a-b;c++){
 const ds=[a,b,c,4-a-b-c],M=[3n,-48n,80n].map((v,j)=>{const [p,q]=mom([a+2*j,b,c,4-a-b-c]);return [p*v,q];});
 const t=M.reduce(([u,v],[x,y])=>[u*y+x*v,v*y],[0n,1n]);
 if(t[0]!==BigInt(a===4)*t[1])throw Error("not S3 reproducer");
 repro++;
}
console.log(JSON.stringify({nodes:q.length,monomialChecks:checks,reproducerChecks:repro,degree:8}));
