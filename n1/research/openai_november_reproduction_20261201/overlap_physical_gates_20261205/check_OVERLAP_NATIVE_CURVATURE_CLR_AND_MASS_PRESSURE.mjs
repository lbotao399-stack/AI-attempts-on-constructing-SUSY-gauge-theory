// Exact rational free symbol and periodic two-flux plaquette algebra.
// Phases carried as integers modulo L², temporal AP signs are scalar and do not alter plaquettes.
let n=0; const ck=x=>{if(!x)throw Error("check "+n);n++};
for(let L=2;L<=12;L++){
const mod=(a,b)=>((a%b)+b)%b;
const shift=(x,j)=>x.map((v,i)=>i===j?mod(v+1,L):v);
const link=(x,j)=>j===0?-L*x[1]*(x[0]===L-1):j===1?x[0]:j===2?-L*x[3]*(x[2]===L-1):x[2];
for(let t=0;t<L**4;t++){
const x=[t%L,Math.floor(t/L)%L,Math.floor(t/L**2)%L,Math.floor(t/L**3)];
for(let i=0;i<4;i++)for(let j=i+1;j<4;j++){
const w=link(x,i)+link(shift(x,i),j)-link(shift(x,j),i)-link(x,j);
ck(mod(w,L*L)===((i===0&&j===1)||(i===2&&j===3)?1:0));
const s=(x,j)=>j===3&&x[3]===L-1?-1:1;
ck(s(x,i)*s(shift(x,i),j)===s(shift(x,j),i)*s(x,j));
}
}}
for(let a=0n;a<=20n;a++)for(let b=0n;b<=20n;b++)for(let c=0n;c<=20n;c++){
const p=[a,b,c,(a+7n*b+3n*c)%21n], ds=p.map(x=>100n+x*x), den=ds.reduce((s,x)=>s*x,1n);
const A=p.reduce((s,x,j)=>s+2n*x*x*(den/ds[j]),0n), S=p.reduce((s,x,j)=>s+(20n*x*(den/ds[j]))**2n,0n);
const H=(A-den)**2n+S;
if(A<=den){ck(S>=A*den&&S<=2n*A*den);ck(H<=2n*den*den);}
else{ck(A<=8n*den&&H>0n);}
if(A===0n)ck(H===den*den);
}
if(typeof console!=="undefined")console.log(n+" exact identities");n
