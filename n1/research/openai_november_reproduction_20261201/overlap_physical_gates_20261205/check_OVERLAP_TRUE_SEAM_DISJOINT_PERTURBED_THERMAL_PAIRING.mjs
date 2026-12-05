// Exact changing-high-log and rooted low Schur identities (not a simulation).
let checks=0n;
function eq(a,b){if(a!==b)throw Error(a+' != '+b); checks++}
for(let x=2n;x<=11n;x++)for(let y=2n;y<=11n;y++)
for(let dx=-1n;dx<=1n;dx++)for(let dy=-1n;dy<=1n;dy++)
for(let xp=-3n;xp<=3n;xp++)for(let yp=-3n;yp<=3n;yp++){
 // Pf high=xy; derivative difference numerator after common denominator.
 let X=x+dx,Y=y+dy, XP=xp+1n,YP=yp-1n;
 eq(x*y*(XP*Y+YP*X)-X*Y*(xp*y+yp*x),
  y*Y*(x*(XP-xp)-dx*xp)+x*X*(y*(YP-yp)-dy*yp));
}
for(let p=1n;p<=8n;p++)for(let u=-3n;u<=3n;u++)
for(let v=-3n;v<=3n;v++)for(let s=-3n;s<=3n;s++){
 // Pf([0 p u 0;-p 0 0 v;-u 0 0 s;0 -v -s 0]).
 let pf=p*s-u*v;eq(pf,p*s+u*(-v));
 // Low raw cofactor B34 with skew orientation; multiplied low Schur.
 let b=2n;eq((p*(s+b)-u*v)-pf,p*b);
}
console.log(checks.toString()+' exact identities');