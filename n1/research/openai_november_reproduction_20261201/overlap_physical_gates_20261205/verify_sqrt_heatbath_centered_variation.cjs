let n=0;const ck=b=>{if(!b)throw Error(n);n++};
// f=(a+bt)^2+(c+dt)^2+e; M upper on |t|≤1 via coefficient l1.
const abs=a=>a<0n?-a:a;
for(let a=-5n;a<=5n;a++)for(let b=-5n;b<=5n;b++)for(let c=-5n;c<=5n;c++)for(let d=-3n;d<=3n;d++)for(let e=0n;e<=3n;e++){
 const f=a*a+c*c+e,g=2n*(a*b+c*d),h=b*b+d*d,M=abs(g)+h;
 ck(g*g<=16n*M*f);
}
// Half paired square-root energy on a finite reference, including rejected endpoints.
for(let k=0;k<3000;k++){
 const p=[1n,2n,3n,5n,7n],s=[2n,3n,4n,11n,13n].map((v,i)=>v*BigInt((k*(i+1)+i)%7));
 const g=[true,true,true,Boolean(k&1),Boolean(k&2)];
 let bad=0n;
 for(let i=0;i<p.length;i++)for(let j=0;j<p.length;j++)if(!g[i]||!g[j])bad+=p[i]*p[j]*(s[i]-s[j])**2n;
 const Z=p.reduce((a,w,i)=>a+w*s[i]*s[i],0n);
 const den=p.reduce((a,w)=>a+w,0n),a0=p.reduce((a,w,i)=>a+(g[i]?0n:w),0n),a1=p.reduce((a,w,i)=>a+(g[i]?0n:w*s[i]*s[i]),0n);
 ck(bad<=2n*(den*a1+a0*Z));
}
console.log(n+' exact positivity/paired heatbath fixtures');
