let n=0; const m=(a,b)=>a<b?a:b;
for(let q=1n;q<=12n;q++)for(let a=0n;a<=2n*q;a++)for(let b=0n;b<=2n*q;b++)for(let c=0n;c<=2n*q;c++){ if(m(q*q*q,a*b*c)<m(q,a)*m(q,b)*m(q,c))throw Error('reject splitting');n++; }
for(let a=0n;a<22n;a++)for(let b=0n;b<22n;b++)for(let u=-4n;u<=4n;u++)for(let v=-4n;v<=4n;v++){let d=m(a,b);if(a*u+b*v!==d*(u+v)+(a-d)*u+(b-d)*v)throw Error('pair accounting');n++;}
console.log(n);