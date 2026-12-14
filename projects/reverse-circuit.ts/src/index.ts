export interface Observation {
  readonly input: number;
  readonly output?: boolean;
}

export function isObservation(value: unknown): value is Observation {
  if (typeof value !== "object" || value === null) return false;
  const candidate = value as Record<string, unknown>;
  return typeof candidate.input === "number" &&
    (candidate.output === undefined || typeof candidate.output === "boolean");
}
